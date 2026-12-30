module

public import Front.Check.Literal
public import Front.Check.Fold

public section

/-
What an expression is worth as a constant (docs/spec 03 §3.6.3).

`Constant.worth` goes through an expression that has been checked, and only where somebody
asks: for a `const`, the number of a case, an argument of an annotation, a pattern, a
condition. So no other expression costs anything for being no constant.

It decides nothing. Which operation stands at a node and what a place makes of a value, the steps of the
expression have left in the state (`Key.chosen`, `Got.made`). What the chosen `Form` and the conversions give
is worked out by `Front.Check.Fold`.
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
  | cond {n : UInt32} {x y : Shape} (c : Bool) (a : Leaves x) (b : Leaves y) : Leaves (.cond n x y)
  /-- An arm that is not chosen and has no value. Nobody looks at it (§3.6.3 point 1). -/
  | unknown {s : Shape} : Leaves s

inductive LeavesAll : List Shape → Type where
  | nil : LeavesAll []
  | cons {s : Shape} {ss : List Shape} (l : Leaves s) (ls : LeavesAll ss) : LeavesAll (s :: ss)

end

def LeavesAll.append : {ss ts : List Shape} → LeavesAll ss → LeavesAll ts → LeavesAll (ss ++ ts)
  | _, _, .nil, ms => ms
  | _, _, .cons l ls, ms => .cons l (ls.append ms)

mutual

/-- The same leaves for the shape in which the check has seen them, whose values can stand at other nodes. None if it has
another form, or a value of another type. -/
def Leaves.on : {s : Shape} → Leaves s → (t : Shape) → Option (Leaves t)
  | .val _ t _, .val v, .val _ u _ => if t.ty = u.ty then some (.val v) else none
  | _, .none, .none _ => some .none
  | _, .some l, .some _ t => return .some (← l.on t)
  | _, .ok l, .ok _ t => return .ok (← l.on t)
  | _, .err l, .err _ t => return .err (← l.on t)
  | _, .array ls, .array _ ts => return .array (← ls.on ts)
  | _, .dict ls ms, .dict _ ks vs => return .dict (← ls.on ks) (← ms.on vs)
  | _, .cond c a b, .cond _ x y => return .cond c (← a.on x) (← b.on y)
  | _, .unknown, _ => some .unknown
  | _, _, _ => none

def LeavesAll.on : {ss : List Shape} → LeavesAll ss → (ts : List Shape) → Option (LeavesAll ts)
  | _, .nil, [] => some .nil
  | _, .cons l ls, t :: ts => return .cons (← l.on t) (← ls.on ts)
  | _, _, _ => none

end

/-- The answer of a condition, in the arm that is chosen. -/
def Leaves.condition : {s : Shape} → Leaves s → Option Bool
  | _, .val (.bool b) => Option.some b
  | _, .cond c a b => if c then a.condition else b.condition
  | _, _ => Option.none

/-- A row on these operands, and what its first operand is then. -/
def row (domain : Folding.Domain) {ps : List Ty} {r : Ty} (f : Row ps r) (vs : List ConstVal) : Except Stop (ConstVal × ConstVal) :=
  Row.fold domain f.name ps r vs

/-- Run the checked conversion on the constant, including nested options and results. -/
def _root_.Check.How.fold {s t : Ty} (h : How s t) (domain : Folding.Domain) (v : ConstVal) : Except Stop ConstVal :=
  if v == .later then .ok .later else (h.unary.eval domain [{ value := v }]).map (·.1)

def arrayOf : {t e : Ty} → ArrayFor t e → List ConstVal → Except Stop ConstVal
  | _, t, .array, xs => (Folding.save (Library.array_push t).name .bareArray xs).map Prod.fst
  | _, _, .packed (b := b) (c := c) _, xs =>
    (Folding.save (Library.packed_push (.builtin b) (.builtin c)).name b (xs.map (Folding.cut b))).map Prod.fst
  | _, _, .bare, xs => (Folding.save (Library.array_push .variant).name .bareArray xs).map Prod.fst

def dictOf : {t k v : Ty} → DictFor t k v → List (ConstVal × ConstVal) → Except Stop ConstVal
  | _, k, v, .dict, xs => (Folding.written (Library.dict_set k v).name xs).map Prod.snd
  | _, _, _, .bare, xs => (Folding.written Library.dict_raw_set.name xs).map Prod.snd

mutual

/-- What is left of `n` items once those of all layers of `v` are taken away; `none` if they are
more: the items of arrays, the entries of dictionaries, the characters of texts, and the fields of
structs, without which a value could double with each constant and have no items. It stops there. -/
def within (n : Nat) (v : ConstVal) : Option Nat :=
  match v with
  | .some v | .ok v | .err v => within n v
  | .fields _ vs | .array _ vs => withinAll n vs
  -- Packed elements count, including the characters of a packed string.
  | .parts t vs => if t.elem?.isNone then some n else withinAll n vs
  | .dict _ kvs => withinPairs n kvs
  | .string s | .stringName s | .nodePath s =>
    let k := s.length
    if k ≤ n then some (n - k) else none
  | .later | .preload .. | .script _ => if n == 0 then none else some (n - 1)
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

mutual

/-- Apply each conversion to the corresponding constant operand. -/
def build (domain : Folding.Domain) : {s : Shape} → {t : Ty} → Build s t → Leaves s → Except Stop ConstVal
  | _, _, _, .unknown => .error .later
  | _, _, .val h, .val v => h.fold domain v
  | _, _, .none, _ | _, _, .nil, _ => .ok .none
  | _, _, .some b, .some l => .some <$> build domain b l
  | _, _, .ok b, .ok l => .ok <$> build domain b l
  | _, _, .err b, .err l => .err <$> build domain b l
  | _, _, .array f bs, .array ls => do return kept (← arrayOf f (← buildAll domain bs ls))
  | _, _, .dict f bs cs, .dict ls ms => do return kept (← dictOf f ((← buildAll domain bs ls).zip (← buildAll domain cs ms)))
  | _, _, .lifted b, .some l => build domain b l
  | _, _, .wrap b, l => .some <$> build domain b l
  | _, _, .then_ b h, l => do h.fold domain (← build domain b l)
  -- Only the arm that is chosen is computed (§3.6.3 point 1).
  | _, _, .cond a b, .cond c x y => if c then build domain a x else build domain b y

def buildAll (domain : Folding.Domain) : {ss : List Shape} → {t : Ty} → BuildAll ss t → LeavesAll ss → Except Stop (List ConstVal)
  | _, _, .nil, .nil => .ok []
  | _, _, .cons b bs, .cons l ls => do
    let x ← build domain b l
    return x :: (← buildAll domain bs ls)

end

def builds (domain : Folding.Domain) : {ss : List Shape} → {ts : List Ty} → Choice.Builds ss ts → LeavesAll ss → Except Stop (List ConstVal)
  | _, _, .nil, .nil => .ok []
  | _, _, .cons b bs, .cons l ls => do
    let x ← build domain b l
    return x :: (← builds domain bs ls)

/-! ## The worth of an expression -/

/-- What an expression is, or why it is no value now. -/
abbrev Ans := Except Worth ((s : Shape) × Leaves s)

def ans (n : UInt32) (t : View) (v : ConstVal) : Ans := .ok ⟨.val n t {}, .val v⟩

/-- The first number that has not yet been solved is a dependency, never a substitute zero. -/
def enumDomain : Judge St Folding.Domain := .walk fun v => .ok {
  member := fun d n => do
    for (_, branch) in v.membersOf d .case do
      let .value (.int i) := v.item (.const branch) | throw (.pending branch)
      if i == n then return true
    return false
  layout := fun d args =>
    let name (x : DeclId) := ((v.decl? x).bind (·.name)).map (fun n => v.fact (.text n)) |>.getD ""
    let (title, tag) := match v.decl? d with
      | some { kind := .case, parent := some p, .. } => (name p, name d)
      | _ => (name d, "")
    let σ := (v.scopeIds d).zip args
    (title, tag, (v.membersOf d .field).map fun (x, f) => (v.fact (.text x), Ty.subst σ (v.partTy f .value)))
  native := Types.has v.hier [] .native }

/-- The operation at the node `n`, for whose failure `spot` stands. -/
def stopped {α : Type} (n : UInt32) (spot : CoreK.Spot) : Stop → Judge St (Except Worth α)
  | .fails kind => pure (.error (.fails spot kind))
  | .later => pure (.error (.is .later))
  | .missing r => pure (.error (.uncomputed n r))
  | .pending d => .stop (.item (.const d))

def ofFolded (n : UInt32) (spot : CoreK.Spot) (t : View) : Folded → Judge St Ans
  | .known v => pure (ans n t (kept v))
  | .not .later => pure (ans n t .later)
  | .never => pure (.error (.not n))
  | .not why => stopped n spot why

/-- All of them. One that is no constant goes before one that fails: the whole is none then. -/
def all : List Ans → Except Worth ((ss : List Shape) × LeavesAll ss)
  | [] => .ok ⟨[], .nil⟩
  | a :: as => match a, all as with
    | .ok ⟨s, l⟩, .ok ⟨ss, ls⟩ => .ok ⟨s :: ss, .cons l ls⟩
    | .error (.not n), _ | _, .error (.not n) => .error (.not n)
    | .error (.is .later), .error w => .error w
    | .error w, _ | _, .error w => .error w

/-- The names of the arguments of a call. -/
def namesOf (as : List Arg) : List (Option NameId) :=
  as.map fun
    | .value _ => none
    | .named _ x _ => some x.name

section
variable (c : Cx)

/-- The check has left something else at `n` than what the tree has there. -/
def lost {α : Type} (n : UInt32) : Judge St α := .refuse (.internal "the constant does not follow from the check") (c.at_ n)

/-- An operation that has been chosen, on operands of these shapes. -/
def applied (intrinsic : Bool) (n : UInt32) (spot : CoreK.Spot) {ss : List Shape} {t : View} (r : Operator.Ready ss t) (ls : LeavesAll ss) : Judge St Ans := do
  let domain ← enumDomain
  match builds domain r.how ls with
    | .error e => stopped n spot e
    | .ok vs => ofFolded n spot t (r.op.form.fold { domain with intrinsic } vs)

def used (intrinsic : Bool) (n : UInt32) (spot : CoreK.Spot) : {ss : List Shape} → {t : View} → Operator.Use ss t → LeavesAll ss → Judge St Ans
  | _, _, .whole r, ls => applied intrinsic n spot r ls
  | _, _, .items r, .cons l (.cons (.array ls) ms) => applied intrinsic n spot r ((LeavesAll.cons l ls).append ms)
  | _, _, .items _, .cons _ (.cons .unknown _) => pure (.error (.is .later))

/-- The `i`-th operation of the node `n`, on operands that are worth `as`. `spot` stands for its failure. -/
def operation (n : UInt32) (i : Nat) (spot : CoreK.Spot) (as : List Ans) (intrinsic : Bool := true) : Judge St Ans := do
  let o ← look (.chosen n i)
  let pureOp : {ss : List Shape} → {t : View} → Operator.Use ss t → Bool
    | _, _, .whole r => r.op.form.isPure
    | _, _, .items r => r.op.form.isPure
  if !pureOp o.use then return .error (.not n)
  match all as with
  | .error w => return .error w
  | .ok ⟨_, ls⟩ =>
    let some ls := ls.on o.operands | lost c n
    used intrinsic n spot o.use ls

/-- The value of the node `n`, which is worth `a` by itself, as its place takes it. -/
def taken (n : UInt32) (a : Ans) : Judge St (Except Worth (View × ConstVal)) := do
  match a with
  | .error w => return .error w
  | .ok x => match ← look (.got n) with
    | .made m =>
      let some l := x.2.on m.shape | lost c n
      match build (← enumDomain) m.build l with
      | .ok v => return .ok (m.type, v)
      | .error e => stopped m.shape.at_ (.node m.shape.at_) e
    | .val t => match x with
      | ⟨.val _ u _, .val v⟩ => if t.ty = u.ty then return .ok (t, v) else lost c n
      | _ => lost c n
    | _ => lost c n

/-- The same as an operand of something else. -/
def settled (n : UInt32) (a : Ans) : Judge St Ans := do
  return (← taken c n a).bind fun (t, v) => ans n t v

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

/- For the inspector, revisit load-time constants and omitted fields, retaining
the known leaves of a constructor even when its other fields need code. -/
variable (defaults : Option (DeclId → ConstVal))

/-- The value that stands under the name or link `n`. `base` is what stands before the dot is worth, if it has a value. -/
def named (n : UInt32) (base : Option Ans) : Judge St Ans := do
  -- Behind a value that is no constant nothing is one, not even a constant (§3.6.3 point 1).
  if let some (.error (.not m)) := base then return .error (.not m)
  let t ← look (.thing n)
  if let .local x := t then
    if !((← look .locals)[x]?.any (·.kind == .const)) then return .error (.not n)
  if let .key x := t then
    let (b, v) ← Literal.nameKey x
    return ← operation c n 0 (.node n) [base.getD (.error (.not n)), ans n (.builtin b) v]
  let some f ← look (.found n) | return .error (.not n)
  if t matches .type _ then
    if f.source matches .itself then return .error (.is .later)
  let found : Ans ← match f.source with
    | .local_ x => do
      match ← look (.constant x) with
      | .is v => pure (ans n f.type v)
      | w => pure (.error w)
    | .constant v => match t, base, defaults, v with
      | .decl .., some _, _, _ => pure (.error (.not n))
      | .decl d _, none, some value, .later => pure (ans n f.type (value d))
      | _, _, _, _ => pure (ans n f.type v)
    | .case => do
      let .decl d _ := t | pure (.error (.is .later))
      pure (ans n f.type (.fields d []))
    | .free _ (some v) => pure (ans n f.type v)
    | .script d v => do
      if ← takesArguments d then Check.unwritten "constants" (c.at_ n)
      pure (ans n f.type v)
    | .free form none => ofFolded n (.name n) f.type (form.fold (← enumDomain) [])
    | .field s x => match base with
      | some (.ok ⟨.val .., .val v⟩) => match v with
        | .fields _ vs => do
          match ← fieldAt s x (← .fact (.members s)) 0 with
          | some i => pure (ans n f.type (vs.getD i .later))
          | none => pure (.error (.not n))
        | _ => pure (.error (.is .later))
      | some (.error w) => pure (.error w)
      | _ => pure (.error (.not n))
    | .component form _ => match base with
      | some (.ok ⟨.val .., .val v⟩) => ofFolded n (.name n) f.type (form.fold (← enumDomain) [v])
      | some (.error w) => pure (.error w)
      | _ => pure (.error (.not n))
    | _ => pure (.error (.not n))
  return narrowed n (← look (.read n)) found
/-- What the name or link `n` is worth in front of the links `next`. None if it stands for a type there or for an enum of the
engine: what is behind the dot is read from no value then. The name of an enum can be a value too, its table (`Read.step`). -/
def inFront (n : UInt32) (base : Option Ans) (next : List Link) : Judge St (Option Ans) := do
  let t ← look (.thing n)
  let named_ := t matches .type _ | .host _ _ (.enum_ _) | .host _ _ (.cls _) | .global _ (.enum_ _)
  if named_ && !next.isEmpty then if (← look (.found n)).isNone then return none
  some <$> named c defaults n base

/-- An inline search consumes the items of the array directly. -/
def byItems (n : UInt32) : Judge St Bool := .look fun (s : St) =>
  let op : Option (Known Chosen) := (s.slot n).chosen[0]?
  match op with
  | some (.ok ⟨_, _, .items _⟩) => .ok true
  | some (.error r) => .error r
  | _ => .ok false

/-- What the inner node is worth, as the node `n` around it, which the checked expression stands for (`Step.same`). So an error about it
has the place where the check has said it. -/
def handedOn (n : UInt32) : Ans → Ans
  | .ok ⟨.val _ t o, .val v⟩ => .ok ⟨.val n t o, .val v⟩
  | a => a

def _root_.Check.instanceType (n : UInt32) : Judge St Bool :=
  Judge.look fun (s : St) => .ok (s.slot n).probe.isOk

mutual

def expr : Expr → Judge St Ans
  | .literal l v => match v with
    | .int x => return ans l.id (.builtin .int) (.int x)
    | .float x => return ans l.id (.builtin .float) (.float x)
    | .bool b => return ans l.id (.builtin .bool) (.bool b)
    | .string x => do
      let (b, v) ← Literal.text l.id x
      return ans l.id (.builtin b) v
    | .stringName x => return ans l.id (.builtin .stringName) (.stringName x)
    | .nodePath x => return ans l.id (.builtin .nodePath) (.nodePath x)
    | .none | .null => return .ok ⟨.none l.id, .none⟩
    | .twoTo63 => .stop (.syntax l.id)
  | .paren l e => handedOn l.id <$> expr e
  | .name l _ => named c defaults l.id none
  | .array l es => do return (all (← exprs es)).map fun ⟨ss, ls⟩ => ⟨.array l.id ss, .array ls⟩
  | .dict l es => do
    let (ks, vs) ← entries es
    match all ks, all vs with
    | .ok ⟨ks, ls⟩, .ok ⟨vs, ms⟩ => return .ok ⟨.dict l.id ks vs, .dict ls ms⟩
    | .error (.not n), _ | _, .error (.not n) => return .error (.not n)
    | .error (.is .later), .error w => return .error w
    | .error w, _ | _, .error w => return .error w
  | .ternary l bs last => do arms l.id (← expr last) bs
  | .unary l .negate (.literal _ .twoTo63) => return ans l.id (.builtin .int) (.int (-9223372036854775808))
  | .unary l op e => do
    let a ← expr e
    match op with
    | .not => return truth a fun b => ans l.id (.builtin .bool) (.bool !b)
    | _ => operation c l.id 0 (.node l.id) [a]
  | .binary l first rest => do
    match ← look (.absence l.id) with
    | some (.known b) => return ans l.id (.builtin .bool) (.bool b)
    | some (.test operand f) =>
      match ← look (.worth operand) with
      | .is v => return ← ofFolded l.id (.operator l.id 0) (.builtin .bool) (f.fold (← enumDomain) [v])
      | w => return .error w
    | none => pure ()
    let a ← expr first
    match rest with
    | (.and, _) :: _ => return both l.id true (a :: (← operands rest))
    | (.or, _) :: _ => return both l.id false (a :: (← operands rest))
    | _ => chain l.id 0 a rest
  | .postfix l base ls => handedOn l.id <$> do
    -- `preload` of a script is the name of its class (§2.3 point 5), as `Check.Walk` has it.
    match base, ls with
    | .name _ Front.Word.is_instance_of, [.call k [.value e, .value t]] =>
      if ← instanceType t.id then return .error (.not l.id)
      return ← operation c k.id 0 (.node k.id) [← settled c e.id (← expr e), ← expr t]
    | .name _ Front.Word.preload, .call k _ :: next =>
      if ← preloadedType k.id then return ← links k.id (← inFront c defaults k.id none next) next
    | _, _ => pure ()
    let start : Option Ans ← match base with
      | .name b _ => match ls with
        | .member .. :: _ | .subscript .. :: _ => inFront c defaults b.id none ls
        | _ => pure none
      | .super _ | .self _ => return .error (.not l.id)
      | base => some <$> expr base
    -- An array that is written there is looked through item by item, and gets no type (§3.2.4).
    let looked (k : UInt32) (x : Ans) (from_ : List Ans) : Judge St Ans := operation c k 0 (.node k) (x :: start.toList ++ from_)
    let other := do
      -- What a name stands for, has a type of its own.
      let start ← if base matches .name .. then pure start else start.mapM (settled c base.id)
      links base.id start ls
    match ls with
    | .member .. :: .call k [.value e] :: ls =>
      if ← byItems k.id then do links k.id (some (← looked k.id (← expr e) [])) ls
      else other
    | .member .. :: .call k [.value e, .value i] :: ls =>
      if ← byItems k.id then do
        links k.id (some (← looked k.id (← expr e) [← settled c i.id (← expr i)])) ls
      else other
    | _ => other
  | e => return .error (.not e.id)
where
  /-- `a` as a condition. -/
  truth (a : Ans) (f : Bool → Ans) : Ans :=
    match a with
    | .ok x => match x.2.condition with
      | some b => f b
      | none => .error (.is .later)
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
    let (b, key) ← Literal.text l.id k
    return (ans l.id (.builtin b) key :: ks, (← expr v) :: vs)
  | .missing l :: _ => .stop (.syntax l.id)

def operands : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List Ans)
  | [] => pure []
  | (_, e) :: es => do return (← expr e) :: (← operands es)

/-- The operators of one node, from the left. `a` is the operand on the left. -/
def chain (n : UInt32) (i : Nat) (a : Ans) : List (SyntaxKinds.BinaryOp × Expr) → Judge St Ans
  | [] => return a
  | (_, e) :: es => do
    let x ← operation c n i (.operator n (.ofNat i)) [a, ← expr e]
    chain n (i + 1) x es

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
    | .ok k, v, rest =>
      let some yes := k.2.condition | return .error (.is .later)
      -- One arm can have no value. If it is the other one that is chosen, that decides.
      if let .error w := if yes then v else rest then return .error w
      let arm : Ans → (s : Shape) × Leaves s := fun | .ok x => x | .error _ => ⟨.none n, .unknown⟩
      return .ok ⟨.cond n (arm v).1 (arm rest).1, .cond yes (arm v).2 (arm rest).2⟩

/-- The links behind the node `b`, which is worth `a`, or is no value. Before a call `a` is that of what the method is asked. -/
def links (b : UInt32) (a : Option Ans) : List Link → Judge St Ans
  | [] => return a.getD (.error (.not b))
  | .member l _ :: ls => do
    links l.id (← match ls with | .call .. :: _ => pure a | _ => inFront c defaults l.id a ls) ls
  | .call l as :: ls => do
    let k ← look (.callee l.id)
    -- A call of a function value is none.
    if k.items then return .error (.not l.id)
    let args ← arguments k.open_ as
    let x : Ans ← match k.target with
      | .build fields _ => built l.id k fields ((namesOf as).zip args)
      | .wrap w => pure <| match args with
        | [.ok ⟨s, a⟩] => match w with
          | .some => .ok ⟨.some l.id s, .some a⟩
          | .ok => .ok ⟨.ok l.id s, .ok a⟩
          | .err => .ok ⟨.err l.id s, .err a⟩
        | [.error w] => .error w
        | _ => .error (.not l.id)
      | .oneOf _ receiver => match receiver, a with
        -- A static function of the engine, behind a value.
        | .unused, some (.error w) => pure (.error w)
        | .unused, _ => do
          let intrinsic := match ← look (.thing b) with
            | .global _ (.utility _) => defaults.isSome
            | .host .. => false
            | _ => true
          operation c l.id 0 (.node l.id) args intrinsic
        | _, some a => operation c l.id 0 (.node l.id) (a :: args) false
        -- `get_child_count()` is one of `self`.
        | _, none => pure (.error (.not l.id))
      | _ => pure (.error (.not l.id))
    links l.id (some (← if ls.isEmpty then pure x else settled c l.id x)) ls
  | .subscript l e :: ls => do
    -- Type arguments, and no subscript.
    if !((← look (.thing l.id)) matches .value) then return ← links l.id none ls
    let x ← operation c l.id 0 (.node l.id) [a.getD (.error (.not b)), ← expr e]
    links l.id (some x) ls
  | .typeArgs l _ :: ls => links l.id none ls
  | .try_ l :: ls => do
    if (← look (.thing l.id)) matches .type _ then return ← links l.id none ls
    let _ ← look (.type l.id)
    return .error (.not l.id)
where
  /-- A struct, or a case with fields. A field that is left out has its default, which has to be
  a constant as well (§3.6.3 point 1). -/
  built (n : UInt32) (k : Callee) (fields : List DeclId) (args : List (Option NameId × Ans)) : Judge St Ans := do
    let owner : Option DeclId ← match k.result, fields with
      | .struct_ s _, _ => pure (some s)
      | _, f :: _ => do pure ((← decl? f).bind (·.parent))
      | _, [] => pure none
    let some owner := owner | return .error (.not n)
    return (← values n k args fields 0).bind fun vs => ans n k.result (kept (.fields owner vs))
  values (n : UInt32) (k : Callee) (args : List (Option NameId × Ans)) : List DeclId → Nat → Judge St (Except Worth (List ConstVal))
    | [], _ => pure (.ok [])
    | f :: fs, i => do
      let name := (k.fields[i]?).map (·.1)
      let v : Except Worth ConstVal ← match args.find? (·.1 == name) with
        | some (_, .error w) => pure (.error w)
        | some (_, .ok ⟨.val .., .val v⟩) => pure (.ok v)
        | some _ => lost c n
        | none => if let some fallback := defaults then pure (.ok (fallback f)) else do
          match ← .item (.const f) with
          | .value v => pure (.ok v)
          | .loose => pure (.error (.not n))
          | .failed => .stop (.item (.const f))
      let vs ← values n k args fs (i + 1)
      if defaults.isSome then return vs.map (v.toOption.getD .later :: ·)
      return match v, vs with
        | .ok v, .ok vs => .ok (v :: vs)
        | .error (.not m), _ | _, .error (.not m) => .error (.not m)
        | .error (.is .later), .error w => .error w
        | .error w, _ | _, .error w => .error w

/-- What the arguments are worth as their places take them, or by themselves where the call is `open_`. -/
def arguments (open_ : Bool) : List Arg → Judge St (List Ans)
  | [] => pure []
  | .value e :: as | .named _ _ e :: as => do
    let x ← expr e
    return (← if open_ then pure x else settled c e.id x) :: (← arguments open_ as)

end

/-- What `e` is worth as its place takes it, which has been checked. -/
def worth (e : Expr) : Judge St Worth := do
  return match ← taken c e.id (← expr c none e) with
    | .ok (_, v) => .is (if Folding.complete true v then kept v else .later)
    | .error w => w

end

end Check.Constant
