import Front.Input
import Front.Check.Walk

/-!
Statements for measuring, until the part `flow` is there: expressions go through the real
`Front.Check.Walk`, and what they lack says so itself. Done here: local variables,
assignments to locals and members, `if`, `return`. A loop runs its body once, a `match` each of
its arms, and their code has no loop and no branches.
-/

namespace Check
open Types CoreK Out Syntax SyntaxKinds
open Front (DeclView)

/-- Not known, for a reason that is this file's. -/
def later : UInt32 := 0xFFFFFFFE

abbrev intTy : View := .builtin .int
abbrev boolTy : View := .builtin .bool
abbrev strTy : View := .builtin .string

def St.named (s : St) (name : NameId) (node : UInt32) (kind : LocalKind) (t : Known View) (v : Option Any) : St :=
  match s with
  | { slots, locals, names, flow := { live, now, vals, shown, rest, kept }, exits, reports, code } =>
    let x := locals.size
    { slots, exits, reports, code
      locals := locals.push ⟨{ name, kind, node }, t, .error (.syntax later), .ok none⟩
      names := names.insert name (x :: names.getD name [])
      flow := { live, shown, rest, kept, now := now.put x { empty := .ok false, held := .ok {} } default, vals := vals.put x v none } }

def St.assignLocal (s : St) (x : LocalId) (v : Option Any) : St :=
  match s with
  | { slots, locals, names, flow := { live, now, vals, shown, rest, kept }, exits, reports, code } =>
    { slots, locals, names, exits, reports, code, flow := { live, now, shown, rest, kept, vals := vals.put x v none } }

/-! ## Statements -/

@[inline] def openBlock (s : St) : Emit.Writer.Outer × St := s.emit (·.start)

/-- Ends a statement whose value is that of the node `n`. -/
def closeValue (c : Cx) (s : St) (o : Emit.Writer.Outer) (n : UInt32) : Option ((t : View) × Block t.ty) × St :=
  match s.slot n with
  | { got := .val t, made := some v, .. } => let (b, s) := s.emit (Val.give v o (c.loc n)); (some ⟨t, b⟩, s)
  | _ => (none, (s.emit (·.close o (.gap (.syntax later) []))).2)

/-- Ends a statement that gives nothing. -/
def closeRun (s : St) (o : Emit.Writer.Outer) : St :=
  (s.emit fun w => let (code, w) := w.close o (.values []); ((), w.push (.run code))).2

def nameText (v : DeclView) (x : NameId) : String := v.fact (.text x)

def atomOf (vals : Array (Option Any)) (x : Nat) : Option Atom := (vals.getD x none).map fun a => a.2.x.atom

/-- `target = e`, where the target is a member of an object or of `self`. The rest of what can
stand there is looked at and not written. -/
def assign (c : Cx) (n : UInt32) (target e : Expr) : Step :=
  let into (l : UInt32) (on : Option UInt32) : Step :=
    let found : Judge St (Option Read.Found) := do Read.valueOf c l (← look (.thing l)) on on.isNone
    (c.valueFor e.id (do return (← found).map (·.type)) (Walk.expr c e)).seq <|
      Step.maybe n (on.toList ++ [e.id]) (α := fun _ => Read.Found) (do return (← found).map fun f => ⟨.void, {}, f⟩) fun t f xs _ => do
        let (on, x) := match on, xs with
          | some _, [on, x] => (on, x)
          | _, [x] => (c.self, x)
          | _, _ => (none, none)
        match f.load, on, x.bind fun x => x.2.checked f.type.ty with
        | .member x k C, some on, some v => Rows.write c.N x k C on v (c.loc n)
        | .static x _, _, some v => Rows.writeStatic c.N x v (c.loc n)
        | _, _, _ => pure ()
        return some (nothing t.ty)
  match target with
  | .name l x => (Read.name c l.id x).seq (into l.id none)
  | .postfix _ (.self _) [.member l (some x)] => (Step.means l.id (member c.site l.id c.view x.name)).seq (into l.id none)
  | .postfix l base links =>
    match links.getLast?, links.dropLast with
    | some (.member k (some x)), init =>
      let on : Expr := if init.isEmpty then base else .postfix l base init
      ((Walk.expr c on).seq (c.value on.id)).seq ((Read.member c k.id on.id false x.name).seq (into k.id (some on.id)))
    | _, _ => (Walk.expr c target).seq (Walk.expr c e)
  | _ => (Walk.expr c target).seq (Walk.expr c e)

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
      s.named x.name l.id .var (written.getD (.error (.syntax later))) none
    | some e =>
      let s := match written with
        | some (.ok t) => (c.valueFor e.id (pure (some t)) (Walk.expr c e)).run v s
        | _ => ((Walk.expr c e).seq (c.value e.id)).run v s
      let (b, s) := closeValue c s o e.id
      match b with
      | some ⟨t, b⟩ =>
        let (y, s) := s.emit (b.var c.N (nameText v x.name))
        s.named x.name e.id .var (.ok t) (some ⟨t.ty, y⟩)
      | none => s.named x.name e.id .var (written.getD (s.slot e.id).got.type) none
  | .assign l op target e =>
    let (o, s) := openBlock s
    let own : Option (LocalId × UInt32 × NameId) := match target with | .name l x => (s.names.getD x []).head?.map (·, l.id, x) | _ => none
    match own with
    | none => closeRun ((if op matches .equal then assign c l.id target e else ((Walk.expr c target).seq (Walk.expr c e)).seq (c.unwritten "places" l.id)).run v s) o
    | some (y, tn, x) =>
      let into := (s.local y).type
      let (at_, s) := if op matches .equal then
          (e.id, match into with
            | .ok t => (c.valueFor e.id (pure (some t)) (Walk.expr c e)).run v s
            | _ => (Walk.expr c e).run v s)
        else (l.id, (((Read.name c tn x).seq (Walk.expr c e)).seq (c.unwritten "calls" l.id)).run v s)
      let (b, s) := closeValue c s o at_
      match b, into with
      | some ⟨t', b⟩, .ok t =>
        if h : t'.ty = t.ty then
          let name := nameText v x
          match Read.ofLocal s.flow.vals y t.ty with
          | some old => let (z, s) := s.emit (old.assign c.N name (h ▸ b)); s.assignLocal y (some ⟨t.ty, z⟩)
          | none => let (z, s) := s.emit (b.var c.N name); s.assignLocal y (some ⟨t'.ty, z⟩)
        else s
      | _, _ => s
  | .expr _ e =>
    let (o, s) := openBlock s
    closeRun ((Walk.expr c e).run v s) o
  | .return_ _ (some e) =>
    let (o, s) := openBlock s
    let s := match v.item (.type c.site.decl .result) with
      | some t => (c.valueFor e.id (pure (some t)) (Walk.expr c e)).run v s
      | none => (Walk.expr c e).run v s
    let (b, s) := closeValue c s o e.id
    match b with
    | some ⟨_, b⟩ => (s.emit fun w => ((), w.push (.run (.ret [b.code])))).2
    | none => s
  | .return_ _ none => (s.emit fun w => ((), w.push (.run (.ret [])))).2
  | .if_ _ bs none => ifs c v bs id s
  | .if_ _ bs (some (.mk _ body)) => ifs c v bs (suite c v body) s
  | .while_ _ e b =>
    let (o, s) := openBlock s
    let s := closeRun ((Walk.expr c e).run v s) o
    loop (suite c v b) s
  | .for_ l x _ e b =>
    let (o, s) := openBlock s
    let s := closeRun ((Walk.expr c e).run v s) o
    let item : Known View := match (s.slot e.id).got.type with
      | .ok (.array t) | .ok (.dict t _) => .ok t
      | .ok (.builtin .int) => .ok intTy
      | .ok (.builtin .string) => .ok strTy
      | .ok (.builtin b) => match b.elem? with | some e => .ok (.builtin e) | none => .error (.syntax later)
      | _ => .error (.syntax later)
    let names := s.names
    let s := match x, item with
      | some x, .ok t =>
        let (y, s) := s.emit fun w => let (i, w) := c.N.id t.ty w; let (y, w) := w.fresh "item" i; (Val.ofVar t.ty y i, w)
        s.named x.name l.id .loop item (some ⟨t.ty, y⟩)
      | some x, _ => s.named x.name l.id .loop item none
      | none, _ => s
    let s := loop (suite c v b) s
    { s with names }
  | .match_ _ e bs =>
    let (o, s) := openBlock s
    let s := closeRun ((Walk.expr c e).run v s) o
    match bs with | .present _ bs => arms c v bs s | .missing _ => s
  | .assert _ e _ =>
    let (o, s) := openBlock s
    closeRun ((Walk.expr c e).run v s) o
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
    let s := (c.valueFor cond.id (pure (some boolTy)) (Walk.expr c cond)).run v s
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
