import Front.Build.Body.Parts

/-
The code of an expression that has been checked.

The checker leaves in its state what each name stands for, what each call goes to and which type each place wants.
Here the tree is gone through once more, and each operation and conversion is asked for again from the judge that
the step of the checker asked, as `Front.Check.Constant` does for the value of a constant. So nothing is chosen by
another rule, and what a round of a loop has only tried is not there. The operators of one node share its slot, so
the type of the left operand comes from here and not from the state.

The state is the one behind the whole body. What was known only at a point of it, the step there has left at the node:
the type that a name is read as (`Key.read`), and what can come of a condition (`Key.outcome`).

What this has no code for is refused as `Issue.internal`, which says nothing against the source.
-/

namespace Front.Build.Selected
open Types Out Syntax Check

/-- The compiler cannot make code of what stands here yet. -/
def noCode {α : Type} (what : String) (at_ : Out.Place) : Judge St α := .refuse (.internal what) at_

/-- A value that is stored as it is written. -/
def isPlain : Ty → ConstVal → Bool
  | .builtin .int, .int _ | .builtin .float, .float _ | .builtin .bool, .bool _ | .builtin .string, .string _
  | .builtin .stringName, .stringName _ | .builtin .nodePath, .nodePath _ => true
  | _, _ => false

/-- What stands before a link: its node, and that of the value before its own dot. -/
structure Before where
  node : UInt32
  on   : Option UInt32 := none

def isCalled : List Link → Bool
  | .call .. :: _ => true
  | _ => false

def bool (b : Bool) : Exp := .const (.builtin .bool) (.bool b)

/-- `and`, or `or`, of these conditions. The next one is only evaluated if those before it leave it open. -/
def connected (and_ : Bool) : List Exp → Exp
  | [] => bool and_
  | [e] => e
  | e :: es => if and_ then .pick e (connected and_ es) (bool false) (.builtin .bool)
    else .pick e (bool true) (connected and_ es) (.builtin .bool)

section
variable (c : Cx)

/-- The first look at the code has said something else. -/
def lost {α : Type} (n : UInt32) : Judge St α := .refuse (.internal "the code does not follow from the check") (c.at_ n)

def value (n : UInt32) (t : View) (e : Exp) : Judge St Worked := do
  let o : Types.Origin ← if asksOrigin t then (·.origin) <$> look (.trace n) else pure {}
  return ⟨.val n t o, .val e⟩

/-- `x`, which the node `n` gives, as its place takes it. -/
def taken (n : UInt32) (x : Worked) : Judge St Exp := do
  let e ← match x, ← look (.goal n) with
    | ⟨.val .., .val e⟩, none => pure e
    | ⟨s, p⟩, goal => do
      let ⟨_, b⟩ ← decide c.where_ s goal
      pure (built c.at_ b p)
  if (← look (.type n)).ty ≠ e.type then lost c n
  return e

/-- The same as an operand of something else. -/
def settled (n : UInt32) (x : Worked) : Judge St Worked := do
  let e ← taken c n x
  value n (← look (.type n)) e

def condition (x : Worked) : Judge St Exp := do return built c.at_ (← fit c.where_ x.1 (.builtin .bool)) x.2

/-- How the condition at `n` comes out, if the check has found that it does so only (§3.7.1 point 5). Where nothing
reaches it, it does not come out at all. -/
def known (n : UInt32) : Judge St (Option Bool) := do
  let (yes, no) ← look (.outcome n)
  return if yes == no then none else some yes

/-- A member that this very class declares for its objects. `n` names it. -/
def own (n : UInt32) (d : DeclId) : Judge St Front.Decl := do
  let some e ← decl? d | lost c n
  let .cls (.script k) [] := c.view | noCode "code outside the class of a file" (c.at_ n)
  if e.parent ≠ some k then noCode "a member of another class" (c.at_ n)
  if e.static then noCode "a static member" (c.at_ n)
  return e

/-- A variable of this class that nothing stands in front of. -/
def variable_ (n : UInt32) (d : DeclId) : Judge St Unit := do
  let e ← own c n d
  if e.kind != .var then noCode "a signal" (c.at_ n)
  if e.getter.isSome || e.setter.isSome then noCode "a property with an accessor" (c.at_ n)

/-- The value of the name or member `n`; none if it stands for a type or a function. `base` is the value before its
dot, at the node `on`. -/
def named (n : UInt32) (on : Option UInt32) (base : Option Exp) : Judge St (Option Worked) := do
  let t ← look (.thing n)
  let some f ← Read.valueOf c n t on | return none
  let type := f.type.ty
  let e : Exp ← match f.source with
    | .local_ x => pure (.var x type)
    | .constant v => if isPlain type v then pure (.const type v) else noCode "a constant of this type" (c.at_ n)
    | .free g => pure (.op (c.at_ n) { form := g } [])
    | .of g => match base with
      | some e => pure (.op (c.at_ n) { form := g } [e])
      | none => lost c n
    | .runtime => match t, on with
      | .decl d _, none => do
        variable_ c n d
        pure (.member (c.at_ n) d type)
      | .decl .., some _ => noCode "a member of another object" (c.at_ n)
      | _, _ => noCode "an object with a global name" (c.at_ n)
    | .property => noCode "a property of the engine or of an interface" (c.at_ n)
    | .field .. => noCode "a field of a struct" (c.at_ n)
    | .case => noCode "a case of an enum" (c.at_ n)
  -- It has the type that is declared, and is read as what tests have shown. What its place makes of that comes later.
  let read ← look (.read n)
  some <$> value n read (if read.ty = type then e else .shown read.ty e)

/-- An operation that has been chosen, on these operands. -/
def applied (n : UInt32) (at_ : Out.Place) {ss : List Check.Shape} {t : View} (r : Operator.Ready ss t) (ps : PartsAll ss) :
    Judge St Worked := value n t (.op at_ { form := r.op.form } (builds c.at_ r.how ps))

/-- An operator that has been chosen, and its operands. -/
def operation : {ss : List Check.Shape} → {t : View} → Operator.Use ss t → PartsAll ss → Op × List Exp
  | _, _, .whole r, ps => ({ form := r.op.form }, builds c.at_ r.how ps)
  | _, _, .items _, .cons _ (.cons p _) => nomatch p

def literal (n : UInt32) (v : Syntax.Literal) : Judge St Worked := do
  match v with
  | .int x => value n (.builtin .int) (.const (.builtin .int) (.int x))
  | .float x => value n (.builtin .float) (.const (.builtin .float) (.float x))
  | .bool x => value n (.builtin .bool) (bool x)
  | .stringName x => value n (.builtin .stringName) (.const (.builtin .stringName) (.stringName x))
  | .nodePath x => value n (.builtin .nodePath) (.const (.builtin .nodePath) (.nodePath x))
  | .string x =>
    let v : Builtin × ConstVal := match (← look (.goal n)).bind Check.Literal.asWanted with
      | some .stringName => (.stringName, .stringName x)
      | some .nodePath => (.nodePath, .nodePath x)
      | _ => (.string, .string x)
    value n (.builtin v.1) (.const (.builtin v.1) v.2)
  | .none | .null => return ⟨.none n, .none⟩
  | .twoTo63 => lost c n

/-- `x == None` at `n`, or with `equal` not set `x != None`. -/
def isNone (n : UInt32) (equal : Bool) (x : Exp) : Judge St Worked := do
  let some f := Operator.isNone x.type | lost c n
  value n (.builtin .bool) (.op ⟨c.site.piece, .operator n 0⟩ { form := if equal then f else Builtin.negated f } [x])

/-- The call `n` of what `b` stands for, with the value `on` before the dot. -/
def called (n : UInt32) (b : Before) (on : Option Worked) (args : List Worked) : Judge St Worked := do
  let k ← look (.callee n)
  match k.target with
  | .wrap w => match args with
    | [⟨s, p⟩] => return match w with
      | .some => ⟨.some n s, .some p⟩
      | .ok => ⟨.ok n s, .ok p⟩
      | .err => ⟨.err n s, .err p⟩
    | _ => lost c n
  | .oneOf es =>
    -- What it is called on has no code: `self`, or the table of an enum.
    if on.isNone && es.any fun e => !(e.receiver (List.replicate e.vars .void)).isEmpty then
      noCode "a method of `self` that the engine has, or of the name of an enum" (c.at_ n)
    let ⟨ss, ps⟩ := all (on.toList ++ args)
    let ⟨_, r⟩ ← Call.choice c n b.on (Call.entries n) ss
    applied c n (c.at_ n) r ps
  | .method d _ _ =>
    if on.isSome then noCode "a call of another object" (c.at_ n)
    if !(← own c n d).body then noCode "a function without a body" (c.at_ n)
    if k.rest.isSome || args.length ≠ k.params.length then noCode "a parameter that takes a default or any number of values" (c.at_ n)
    let some es := args.mapM Worked.exp? | lost c n
    value n k.result (.call (c.at_ n) d es k.result.ty)
  | .static _ => noCode "a static function" (c.at_ n)
  | .direct .. => noCode "a call of `super` or of a struct" (c.at_ n)
  | .create _ | .build .. => noCode "a new object, struct or case" (c.at_ n)
  | .bind => noCode "`bind`" (c.at_ n)

mutual

def expr : Expr → Judge St Worked
  | .literal l v => literal c l.id v
  | .paren l e => do
    match ← expr e with
    -- All that is known of the inner node is known of this one.
    | ⟨.val _ t o, .val x⟩ => return ⟨.val l.id t o, .val x⟩
    | x => return x
  | .name l _ => do
    let some x ← named c l.id none none | noCode "a type or a function as a value" (c.at_ l.id)
    return x
  | .ternary l bs last => do arms l.id (← expr last) bs
  | .unary l .negate (.literal _ .twoTo63) => value l.id (.builtin .int) (.const (.builtin .int) (.int (-9223372036854775808)))
  | .unary l op e => do
    let x ← expr e
    match op with
    | .not => value l.id (.builtin .bool) (.pick (← condition c x) (bool false) (bool true) (.builtin .bool))
    | op =>
      let ⟨_, r⟩ ← Operator.unaryOf c l.id e.id op [x.1]
      applied c l.id ⟨c.site.piece, .operator l.id 0⟩ r (.cons x.2 .nil)
  | .binary l first rest => do
    let x ← expr first
    let others := operands rest
    let along := chain l.id first.id 0 x rest
    let joined (and_ : Bool) : Judge St Worked := do
      value l.id (.builtin .bool) (connected and_ (← (x :: (← others)).mapM (condition c)))
    match rest with
    | (.and, _) :: _ => joined true
    | (.or, _) :: _ => joined false
    | _ => match Walk.nullIn first rest with
      | some (op, .both) => value l.id (.builtin .bool) (bool (op matches .equal))
      | some (op, .right) => isNone c l.id (op matches .equal) (← taken c first.id x)
      | some (op, .left) =>
        let ([(_, e)], [y]) := (rest, ← others) | lost c l.id
        isNone c l.id (op matches .equal) (← taken c e.id y)
      | none => along
  | .postfix l base ls => do
    let x ← match base, ls with
      -- The check of these two looks at what stands in the brackets, and leaves nothing at the name.
      | .name b Front.Word.is_instance_of, _ => noCode "`is_instance_of`" (c.at_ b.id)
      | .name b Front.Word.preload, _ => noCode "`preload`" (c.at_ b.id)
      | .name b _, ls => do
        let start ← if isCalled ls then pure none else named c b.id none none
        links { node := b.id } start ls
      -- A member of `self` is one without anything before it.
      | .self _, .member m (some _) :: ls => do
        let start ← if isCalled ls then pure none else named c m.id none none
        links { node := m.id } start ls
      | .self b, _ => noCode "`self` as a value" (c.at_ b.id)
      | .super b, _ => noCode "`super`" (c.at_ b.id)
      | base, ls => do
        let x ← settled c base.id (← expr base)
        links { node := base.id } (some x) ls
    match x with
    | ⟨.val _ t o, .val x⟩ => return ⟨.val l.id t o, .val x⟩
    | x => return x
  | .self l => noCode "`self` as a value" (c.at_ l.id)
  | .super l => noCode "`super`" (c.at_ l.id)
  | .array l _ => noCode "an array that is written out" (c.at_ l.id)
  | .dict l _ => noCode "a dictionary that is written out" (c.at_ l.id)
  | .lambda l .. => noCode "a lambda" (c.at_ l.id)
  | .getNode l _ => noCode "a path to a node" (c.at_ l.id)
  | .cast l .. => noCode "`as`" (c.at_ l.id)
  | .typeTest l .. => noCode "`is`" (c.at_ l.id)
  | .await l _ => noCode "`await`" (c.at_ l.id)
  | .type l _ | .hole l _ => lost c l.id

def operands : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List Worked)
  | [] => pure []
  | (_, e) :: es => do return (← expr e) :: (← operands es)

/-- The operators of one node, from the left. `left` is the node on the left, and then `n` itself with the result
so far, which is `x`. -/
def chain (n left : UInt32) (i : Nat) (x : Worked) : List (SyntaxKinds.BinaryOp × Expr) → Judge St Worked
  | [] => return x
  | (op, e) :: es => do
    let y ← expr e
    let ⟨t, u⟩ ← Operator.binaryOf c n left e.id op i [x.1, y.1]
    let (o, operands) := operation c u (.cons x.2 (.cons y.2 .nil))
    chain n n (i + 1) (← value n t (.op ⟨c.site.piece, .operator n (.ofNat i)⟩ o operands)) es

/-- `v0 if c0 else ... else last`. -/
def arms (n : UInt32) (last : Worked) : List (Expr × Expr) → Judge St Worked
  | [] => return last
  | (v, k) :: bs => do
    let k ← condition c (← expr k)
    let v ← expr v
    let rest ← arms n last bs
    return ⟨.cond n v.1 rest.1, .cond k v.2 rest.2⟩

/-- The links behind `b`, which has the value `a`, if it has one. -/
def links (b : Before) (a : Option Worked) : List Link → Judge St Worked
  | [] => do
    let some x := a | noCode "a type or a function as a value" (c.at_ b.node)
    return x
  | .member l _ :: ls => do
    let on := a.map fun _ => b.node
    if isCalled ls then links { node := l.id, on } a ls
    else
      let base ← match a with
        | none => pure none
        | some x => match x.exp? with
          | some e => pure (some e)
          | none => lost c l.id
      links { node := l.id, on } (← named c l.id on base) ls
  | .call l as :: ls => do
    let k ← look (.callee l.id)
    -- Where the arguments decide which signature it is, they keep their form until that is chosen.
    let args ← arguments (k.waits && !k.alone) as
    links { node := l.id } (some (← called c l.id b a args)) ls
  | .subscript l e :: ls => do
    if !((← look (.thing l.id)) matches .value) then noCode "type arguments" (c.at_ l.id)
    let some x := a | lost c l.id
    let i ← expr e
    let ⟨_, r⟩ ← Operator.subscriptOf c l.id b.node [x.1, i.1]
    links { node := l.id } (some (← applied c l.id (c.at_ l.id) r (.cons x.2 (.cons i.2 .nil)))) ls
  | .typeArgs l _ :: _ => noCode "type arguments" (c.at_ l.id)
  | .try_ l :: _ => noCode "`?` behind a value" (c.at_ l.id)

def arguments (waits : Bool) : List Arg → Judge St (List Worked)
  | [] => pure []
  | .value e :: as => do
    let x ← expr e
    let x ← if waits then pure x else settled c e.id x
    return x :: (← arguments waits as)
  | .named l _ _ :: _ => noCode "an argument with a name" (c.at_ l.id)

end

end

end Front.Build.Selected
