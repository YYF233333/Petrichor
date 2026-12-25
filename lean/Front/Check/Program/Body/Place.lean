import Front.Check.Program.Body.Expr

/-
What an assignment writes (§4.3.2).

The value on the right is there first. Then what stands on the left is gone through from the outside in: each object, each
container and each index once. A part of a value, as `position.x`, is written by putting a new value into what holds
the whole. That is read only then, once, and written back once.

`Holder` is what the left side comes to, and `Holder.opened` gives the read and the write of it. Both are made of the same
expressions and statements as everything else, so whoever writes the program has no rule about parts.
-/

namespace Front.Check.Program.Selected
open Types Out Syntax _root_.Check

/-- What holds the value that an assignment writes. The expressions in it stand in the order in which they are evaluated. -/
inductive Holder where
  | var (x : VarId) (type : Ty)
  | cell (at_ : Out.Place) (x : Cell) (type : Ty)
  /-- An item of a container, which all have that share it. `read` takes the container and the key, and `write` the value
  too. -/
  | item (at_ : Out.Place) (box key : Exp) (read write : Op)
  /-- An item of a container that is only a copy of what `of` has, and goes back there with the new one. -/
  | copied (of : Holder) (at_ : Out.Place) (key : Exp) (read write : Op)
  /-- A part of the value in `of`. `read` takes that and the index, if there is one. `write` gives it with another part, which
  it takes last. -/
  | part (of : Holder) (at_ : Out.Place) (index : List Exp) (read write : Op)
  /-- What is inside of the value in `of`, a `type` under layers of `Option` that tests have shown to be there. -/
  | inside (of : Holder) (at_ : Out.Place) (type : Ty)
  /-- `of`, which does not need the value of `first`: a static variable behind an object. That is evaluated all the same. -/
  | behind (first : Exp) (of : Holder)

/-- The locals by their numbers in the checker, and behind them the values that are kept for a moment. -/
abbrev Making := StateT (Array Var) (Judge St)

/-- `e` is evaluated here, and stands for its value from then on. -/
def keep (e : Exp) : Making (List Stm × Exp) := do
  if e matches .const .. | .var .. | .self .. then return ([], e)
  let x := (← get).size
  modify (·.push { name := "kept", type := e.type })
  return ([.bind x e], .var x e.type)

def keepAll : List Exp → Making (List Stm × List Exp)
  | [] => return ([], [])
  | e :: es => do
    let (k, e) ← keep e
    let (l, es) ← keepAll es
    return (k ++ l, e :: es)

/-- The value in it, where nothing is written. -/
def Holder.now : Holder → Exp
  | .var x t => .var x t
  | .cell at_ x t => .read at_ x t
  | .item at_ box key read _ => .op at_ read [box, key]
  | .copied of at_ key read _ => .op at_ read [of.now, key]
  | .part of at_ index read _ => .op at_ read (of.now :: index)
  | .inside of _ t => .shown t of.now
  | .behind first of => .after first of.now

def keptCell : Cell → Making (List Stm × Cell)
  | .of (.on e) x => do
    let (k, e) ← keep e
    return (k, .of (.on e) x)
  | x => return ([], x)

/-- The same place, once what the way to it takes has been evaluated. -/
def Holder.kept : Holder → Making (List Stm × Holder)
  | .var x t => return ([], .var x t)
  | .cell at_ x t => do
    let (k, x) ← keptCell x
    return (k, .cell at_ x t)
  | .item at_ box key read write => do
    let (k, box) ← keep box
    let (l, key) ← keep key
    return (k ++ l, .item at_ box key read write)
  | .copied of at_ key read write => do
    let (k, of) ← of.kept
    let (l, key) ← keep key
    return (k ++ l, .copied of at_ key read write)
  | .part of at_ index read write => do
    let (k, of) ← of.kept
    let (l, index) ← keepAll index
    return (k ++ l, .part of at_ index read write)
  | .inside of at_ t => do
    let (k, of) ← of.kept
    return (k, .inside of at_ t)
  | .behind first of => do
    -- It stays until the end of the statement, as all that an expression makes (§4.3.1 point 1).
    let (k, _) ← keep first
    let (l, of) ← of.kept
    return (k ++ l, of)

/-- How the value at a place is read, and how another one is written there. -/
structure Opened where
  read  : Exp
  write : Exp → Stm

/-- `e` under as many new layers of `Option` as `t` has around its type. -/
def wrapped (at_ : Out.Place) (t : Ty) (e : Exp) : Exp :=
  go (t.peel.1 - e.type.peel.1) e
where
  go : Nat → Exp → Exp
    | 0, e => e
    | n + 1, e =>
      let x : Form [e.type] e.type := .arg 0
      go n (.op at_ { form := Builtin.of1 makeSome x } [e])

/-- Reads each whole that the place is a part of. Nothing on the way to it is evaluated again (`Holder.kept`). -/
def Holder.opened : Holder → Making (List Stm × Opened)
  | .var x t => return ([], { read := .var x t, write := .set x })
  | .cell at_ x t => return ([], { read := .read at_ x t, write := .store at_ x })
  | .item at_ box key read write => return ([], { read := .op at_ read [box, key], write := fun e => .run (.op at_ write [box, key, e]) })
  | .copied of at_ key read write => do
    let (k, o) ← of.opened
    let (l, whole) ← keep o.read
    return (k ++ l, { read := .op at_ read [whole, key], write := fun e => .block [.run (.op at_ write [whole, key, e]), o.write whole] })
  | .part of at_ index read write => do
    let (k, o) ← of.opened
    let (l, whole) ← keep o.read
    return (k ++ l, { read := .op at_ read (whole :: index), write := fun e => o.write (.op at_ write (whole :: index ++ [e])) })
  | .inside of at_ t => do
    let (k, o) ← of.opened
    return (k, { read := .shown t o.read, write := fun e => o.write (wrapped at_ o.read.type e) })
  | .behind first of => do
    let (k, o) ← of.opened
    return (.run first :: k, o)

/-- `ls` up to its last call, and the rest. What stands before a call is only read. -/
def cutAtCall (ls : List Link) : List Link × List Link :=
  let rest := (ls.reverse.takeWhile fun l => !Walk.isCall l).reverse
  (ls.take (ls.length - rest.length), rest)

section
variable (c : At)

/-- What stands before a link on the left side: a place with a value, a value that comes from no place, or a type. -/
inductive Left where
  | holder (h : Holder)
  | value (e : Exp)
  | type

/-- The place of the local, variable or property that `b` names. `a` is the value before its dot. `last`: nothing stands
behind it. -/
def placeOf (b : Before) (a : Option Exp) (last : Bool) : Judge St Left := do
  let n := b.node
  let t ← look (.thing n)
  let cell : Judge St Left := do
    let some f ← Read.valueOf c n t b.on | lost c n
    let x ← cellOf c b a t
    let h : Holder := .cell (c.at_ n) x f.type.ty
    return .holder <| match x, a with
      | .static .., none | .static .., some (.const ..) | .static .., some (.var ..) | .static .., some (.self ..) => h
      | .static .., some first => .behind first h
      | _, _ => h
  match t with
  | .local x => do
    let t := (← look (.declared x)).ty
    return .holder (if c.late.contains x then .inside (.var x (.option t)) (c.at_ n) t else .var x t)
  | .decl d _ => if (← decl? d).any (·.kind == .var) then cell else read
  | .host (.cls (.engine k)) x (.prop ..) =>
    -- What `@owner` promises is looked at when it is read.
    if !last && k = Front.Word.Node && (← .fact (.text x)) == "owner" then read else cell
  | _ => read
where
  read : Judge St Left := do
    match ← named c b a with
    | some x => match x.exp? with
      | some e => return .value e
      | none => lost c b.node
    | none => return .type

/-- `h`, whose value is that of the name or member `n`, as what tests have shown of it, to write a part of that. -/
def narrowed (n : UInt32) (h : Holder) : Judge St Holder := do
  let t := (← look (.read n)).ty
  let is := h.now.type
  if t = is then return h
  if layers (is.peel.1 - t.peel.1) t = is then return .inside h (c.at_ n) t
  noCode "an assignment to a part of what `is` has found in a variable" (c.at_ n)

/-- The value that is there where the way goes on, which is that of the node `n`. -/
def Left.whole (n : UInt32) : Left → Judge St (Option Exp)
  | .holder h => do
    let some x := (← viewed c n h.now).exp? | lost c n
    return some x
  | .value e => pure (some e)
  | .type => pure none

/-- The place behind `b`, whose value is at `x`. -/
def leftLinks (b : Before) (x : Left) : List Link → Judge St Holder
  | [] => do
    let .holder h := x | lost c b.node
    return h
  | .member l _ :: ls => do
    match ← look (.thing l.id) with
    -- A part of a value of the engine.
    | .host (.builtin t) y (.prop r ..) => do
      let .holder h := x | noCode "a part of a value that no variable has" (c.at_ l.id)
      let h ← narrowed c b.node h
      let name ← .fact (.text y)
      let read : Op := { form := Builtin.Host.member t name r.ty }
      let set : Form [.builtin t, r.ty] (.builtin t) := Builtin.of2 (Builtin.Host.row (Builtin.Host.named t s!"with_{name}")) (.arg 0) (.arg 1)
      leftLinks { node := l.id, from_ := .value b.node } (.holder (.part h (c.at_ l.id) [] read { form := set })) ls
    | _ => do
      let a ← x.whole c b.node
      let next : Before := { node := l.id, from_ := if a.isSome then .value b.node else .type b.node }
      leftLinks next (← placeOf c next a ls.isEmpty) ls
  | .subscript l e :: ls => do
    if !((← look (.thing l.id)) matches .value) then noCode "type arguments" (c.at_ l.id)
    let on ← look (.type b.node)
    let at_ := c.at_ l.id
    let key ← taken c e.id (← expr c e)
    let some whole ← x.whole c b.node | lost c l.id
    if whole.type ≠ on.ty then lost c l.id
    let next : Before := { node := l.id, from_ := .value b.node }
    match Builtin.index on.ty with
    | some i => do
      let some write := i.write | lost c l.id
      let (read, write) : Op × Op := ({ form := i.read }, { form := write })
      let item : Holder ← match provides whole, x with
        | .itself, _ => pure (.item at_ whole key read write)
        | .copy .., .holder h => pure (.copied h at_ key read write)
        | .copy .., _ => lost c l.id
        | .unknown what, _ => noCode what at_
      leftLinks next (.holder item) ls
    | none => do
      let .builtin t := on | lost c l.id
      let .holder h := x | noCode "a part of a value that no variable has" at_
      let some r := (← .fact (.builtin t)).index | lost c l.id
      let some read := Builtin.Host.item t r.ty | lost c l.id
      let set : Form [.builtin t, .builtin .int, r.ty] (.builtin t) :=
        Builtin.of3 (Builtin.Host.row (Builtin.Host.named t "with_axis")) (.arg 0) (.arg 1) (.arg 2)
      leftLinks next (.holder (.part (← narrowed c b.node h) at_ [key] { form := read } { form := set })) ls
  | l :: _ => lost c l.id

/-- What the left side `target` of an assignment comes to, and the node whose value it has. -/
def target : Expr → Judge St (Holder × UInt32)
  | .paren _ e => target e
  | .name l _ => do
    let .holder h ← placeOf c { node := l.id } none true | lost c l.id
    return (h, l.id)
  | .postfix l base ls => do
    let last := (ls.getLast?.map Link.id).getD base.id
    let (before, after) := cutAtCall ls
    let own (n : UInt32) (after : List Link) : Judge St Holder := do
      leftLinks c { node := n } (← placeOf c { node := n } none after.isEmpty) after
    let h ← match before, base, after with
      | [], .name b _, after => own b.id after
      | [], .self _, .member m (some _) :: after => own m.id after
      | [], base, after => do
        let some x := (← settled c base.id (← expr c base)).exp? | lost c base.id
        leftLinks c { node := base.id } (.value x) after
      | before, base, after => do
        let some x := (← expr c (.postfix l base before)).exp? | lost c l.id
        leftLinks c { node := (before.getLast?.map Link.id).getD base.id } (.value x) after
    return (h, last)
  | e => lost c e.id

/-- `target op= e` at `n`, where `right` is what the node `e` gives. -/
def assigned (n : UInt32) (op : SyntaxKinds.AssignOp) (to : Expr) (e : UInt32) (right : Worked) : Making (List Stm) := do
  let (h, last) ← target c to
  let parts ← match Place.operator op, h with
    -- One write, which takes the way to its place after the value.
    | none, .var .. | none, .inside (.var ..) .. | none, .cell .. => do
      let v ← taken c e right
      let (_, o) ← h.opened
      pure [o.write v]
    | none, .item .. => do
      let (first, v) ← keep (← taken c e right)
      let (_, o) ← h.opened
      pure (first ++ [o.write v])
    | none, h => do
      let (first, v) ← keep (← taken c e right)
      let (way, h) ← h.kept
      let (wholes, o) ← h.opened
      pure (first ++ way ++ wholes ++ [o.write v])
    | some op, h => do
      -- The operation stands at the whole statement (§4.1.3), and takes the place as what tests have shown of it.
      let (way, h) ← h.kept
      let (wholes, o) ← h.opened
      let left ← viewed c last o.read
      let ⟨t, u⟩ ← Operator.binaryOf c n last e op 0 [left.1, right.1]
      let (f, [x, y]) := operation c u (.cons left.2 (.cons right.2 .nil)) | lost c n
      let (first, y) ← keep y
      let v ← taken c n (← value n t (.op (c.at_ n) f [x, y]))
      pure (first ++ way ++ wholes ++ [o.write v])
  -- Replacing the old value ends its narrowed view before the temporaries of this
  -- assignment go out of scope (§4.3.1 points 1 and 2).
  let gone : List Found := match h with
    | .var x _ | .inside (.var x _) .. => c.found.filter (·.x == x)
    | _ => []
  let steps := parts ++ gone.map fun f => .set f.kept (nothing (c.at_ n) f.type)
  return match steps with
    | [s] => [s]
    | ss => [.block ss]

end

end Front.Check.Program.Selected
