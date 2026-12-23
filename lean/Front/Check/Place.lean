import Front.Check.Flow
import Front.Check.Operator

/-
What is assigned to (§3.5.5, §4.3.2).

`a.b[i].x = e` runs `e` first, then what stands on the left from the outside in, and writes last.
But `e` wants the type of the place, so the left side is looked at once before it runs, and of that
only the type stays (`Judge.after`).

A step of the left side is a `Seg`. What it finds there is shared, an object or a container, and is
read at once: whatever is written in it, is written there. Or it is a value of several parts, a
struct or a `Vector2`. Then the whole of it is made anew and written to where it was, and is read as
late as that (`Place.fill`). `into` says for each step where a new whole goes, and both the errors
and the code follow from it.

Whether a packed array behind an interface is shared, only the object tells. So the code asks it: a
shared one is read at once, and a copy as late as every whole (`Place.half`).
-/

namespace Check

/-- What `j` finds, where somebody else reports why it finds nothing. -/
def _root_.Out.Judge.silent {α : Type} (j : Out.Judge St α) : Out.Judge St α where
  run v s := ((j.run v s).1, [])
  known h l e := j.known h l e
  quiet _ _ := .refl _

/-- What `j` finds behind `m`, of which nothing stays, no error either. -/
def _root_.Out.Judge.after {α : Type} (m : Step) (j : Out.Judge St α) : Out.Judge St α where
  run v s := ((j.run v (m.run v s)).1, [])
  known h l e := j.known h (m.keeps h l) e
  quiet _ _ := .refl _

/-! ## Errors at another place -/

section
variable (p q : Out.Place)

def placed (x : Out.Place) : Out.Place := if x = p then q else x

def placedWhy : Out.Reason → Out.Reason
  | .here x => .here (placed p q x)
  | r => r

def placedDiag (d : Out.Diag) : Out.Diag := { d with at_ := match d.at_ with | .code x => .code (placed p q x) | x => x }

theorem placedDiag_key {d e : Out.Diag} (h : d.key = e.key) : (placedDiag p q d).key = (placedDiag p q e).key := by
  simp only [Out.Diag.key, Prod.mk.injEq] at h
  simp only [Out.Diag.key, placedDiag, h.1, h.2]

/-- `j`, whose errors at the place `p` stand at `q`. -/
def _root_.Out.Judge.moved {α : Type} (j : Out.Judge St α) : Out.Judge St α where
  run v s := let r := j.run v s; (r.1.mapError (placedWhy p q), r.2.map (placedDiag p q))
  known {v w s t a} h l e := by
    dsimp only at e ⊢
    cases k : (j.run v s).1 with
    | error r => simp [k, Except.mapError] at e
    | ok b => rw [k] at e; rw [j.known h l k]; exact e
  quiet {v w s t} h l := by
    show Out.fewer (List.map _ _) (List.map _ _)
    intro d m
    obtain ⟨e, i, rfl⟩ := List.mem_map.mp m
    obtain ⟨f, n, k⟩ := j.quiet h l e i
    exact ⟨_, List.mem_map.mpr ⟨f, n, rfl⟩, placedDiag_key p q k⟩

end

namespace Place
open Types CoreK Out
open Front (DeclView)
open Read (Load)

local infixr:60 " ≫ " => Step.seq

/-- A name, a member or an element on the left side. -/
structure Seg where
  node  : UInt32
  /-- What stands before the dot or the bracket. -/
  on    : Option UInt32 := none
  /-- The expression in the brackets. -/
  index : Option UInt32 := none
  /-- The name stands alone or behind `self`. -/
  own   : Bool := false
  deriving Inhabited

/-! ## What a step finds -/

/-- `on[key]`, where `on` is an `of`. -/
structure Element where
  of    : Ty
  key   : Ty
  type  : View
  read  : Form [of, key] type.ty
  /-- Writes it in the container. -/
  write : Option (Form [of, key, type.ty] .void) := none
  /-- The value that is like `on` but for this. -/
  anew  : Option (Form [of, key, type.ty] of) := none
  /-- What `op=` reads and writes it with. -/
  lock  : Option (Builtin.Lock of key type.ty) := none

/-- What stands in the brackets behind a `t`, which the node `base` gives. `key` reports it if nothing
can, and all others ask silently. -/
def element (c : Cx) (t : View) (base : UInt32) : Judge St Element := do
  match Builtin.index t.ty with
  | some i =>
    let v : View := match t with | .array v | .dict _ v => v | _ => i.value.unnamed
    if h : i.value = v.ty then
      return { of := _, key := i.key, type := v, read := h ▸ i.read, write := i.write.map (h ▸ ·), lock := i.lock.map (h ▸ ·) }
    else .stop (.syntax base)
  | none =>
    if let .builtin b := t then
      if let some r := (← .fact (.builtin b)).index then
        if let some (read, anew) := Builtin.Host.item b r.ty then
          return { of := _, key := _, type := r, read, anew := some anew }
    .refuse (.notIterable t.ty .subscript) (c.at_ base)

/-- The value is one of several parts, which nobody shares. `copied`: it comes from a property of
the engine, whose packed arrays are copies. -/
def isWhole (copied : Bool) : View → Bool
  | .struct_ .. => true
  | .builtin b => match b with
    | .bool | .int | .float | .string | .stringName | .nodePath | .rid
    | .bareArray | .bareDict | .bareCallable | .bareSignal => false
    | b => copied || b.elem?.isNone
  | _ => false

/-- It can be a copy: a method of the engine gives it, or an interface, whose property can be one of the
engine. -/
def isCopy : {t : View} → Load t → Bool
  | _, .of _ | _, .getter _ _ (.iface ..) => true
  | _, _ => false

/-- What a dictionary has under a name behind a dot, which stands for a text (§3.5.2). -/
def keyText (g : Seg) : Judge St (Option String) := do
  if g.index.isSome then return none
  match ← look (.thing g.node) with
  | .key x => some <$> .fact (.text x)
  | _ => return none

/-- The element that `g` is, with its index or the text that is its key. -/
def elementOf (c : Cx) (g : Seg) : Judge St (Option Element) := do
  let some on := g.on | return none
  if g.index.isNone then if (← keyText g).isNone then return none
  some <$> (element c (← look (.type on)) on).silent

/-- How a text becomes a key of the type `t`. -/
def asKey (c : Cx) (n : UInt32) (t : Ty) : Judge St (How (.builtin .string) t) := do
  let string : Ty := .builtin .string
  match ← convert { at_ := c.at_ n, Δ := c.Δ, is := string, wants := t } string t with
  | some h => return h
  | none => .refuse (.mismatch string t) (c.at_ n)

/-- What is read at the name or member `g`. Of a constant only the type is asked for: it cannot be
written, and `into` says so. -/
def found (c : Cx) (g : Seg) : Judge St (Option Read.Found) := do
  let t ← look (.thing g.node)
  if (← keyText g).isSome then
    let some e ← elementOf c g | return none
    let _ ← asKey c g.node e.key
    return some { type := e.type, load := .case 0 }
  if let .decl d args := t then
    if (← decl? d).any (·.kind == .const) then return some { type := ← Read.typeAt d .value args, load := .case 0 }
  Read.valueOf c g.node t g.on g.own

/-- The name or member `g`, whose meaning is known. With `last`, it is what is assigned to. Its value
is read here only if something is written in it. -/
def step (c : Cx) (g : Seg) (last : Bool) : Step :=
  Step.maybe g.node g.on.toList (α := Load)
    (do
      let f ← if last then found c g else Read.valueOf c g.node (← look (.thing g.node)) g.on g.own
      return f.map fun f => ⟨f.type, f.trace, f.load⟩)
    fun t l xs vals =>
      if last || isWhole (isCopy l) t then pure none
      else l.run c g.node (match g.on with | some _ => xs.head?.join | none => c.self) vals

/-- The value of `g` is read behind what stands in the brackets or the parentheses after it. -/
def isLate (c : Cx) (g : Seg) : Judge St Bool := do
  if (← elementOf c g).isSome then return isWhole false (← look (.type g.node))
  let some f ← Read.valueOf c g.node (← look (.thing g.node)) g.on g.own | return false
  return isWhole (isCopy f.load) f.type

/-- The type that the index of `g` wants. -/
def key (c : Cx) (on : UInt32) : Judge St (Option View) := do return some (← element c (← look (.type on)) on).key.unnamed

/-- The element `g`. -/
def item (c : Cx) (n on index : UInt32) (last : Bool) : Step :=
  Step.maybe n [on, index] (α := fun t => { e : Element // e.type.ty = t.ty })
    (do
      let e ← (element c (← look (.type on)) on).silent
      -- Without its key, nobody says which.
      let _ ← look (.type index)
      return some ⟨e.type, {}, ⟨e, rfl⟩⟩)
    fun t e xs _ => do
      if last || isWhole false t then return none
      let [some on, some i] := xs | return none
      let ⟨_, on⟩ ← Read.asIs c n e.1.of on
      match on.checked e.1.of, i.2.checked e.1.key with
      | some on, some i => some <$> (e.2 ▸ e.1.read).run c.N (c.loc n) (.cons on (.cons i .nil))
      | _, _ => return none

/-! ## Where a new value goes -/

inductive Into where
  | local_ (x : LocalId)
  | slot (x k : DeclId) (C t : Ty)
  | setter (x k : DeclId) (C t : Ty)
  | static (x : DeclId) (ensure : Option Ty) (t : Ty)
  | staticSet (f : DeclId) (way : Rows.Way) (ensure : Option Ty) (t : Ty)
  | host (s : Engine.Setter)
  /-- Into the container before the brackets. -/
  | inside (e : Element) (f : Form [e.of, e.key, e.type.ty] .void)
  /-- What stands before is made anew with it. -/
  | element (e : Element) (f : Form [e.of, e.key, e.type.ty] e.of)
  | part (R t : Ty) (f : Form [R, t] R)
  | field (S : Ty) (x : NameId) (ps : List (NameId × Ty))

/-- The value before the dot is a new one behind this. -/
def Into.anew : Into → Bool
  | .element .. | .part .. | .field .. => true
  | _ => false

/-- The place at the node `n` cannot be written. -/
def refuse {α : Type} (c : Cx) (n : UInt32) (why : Out.Fixed) : Judge St α := .refuse (.notWritable why) (c.at_ n)

/-- What the node `n` gives is part of a constant, one of a script or of this function. What a variable
got from one is not, though changing it fails when the program runs (§3.5.5 point 1). -/
def isConst (n : UInt32) : Judge St Bool := return (← look (.trace n)).const

/-- Why the local `x` cannot be assigned, if it cannot (§3.5.5). -/
def fixed (x : LocalId) : Judge St (Option Out.Fixed) := do
  let some d := (← look .locals)[x]? | return none
  match d.kind with
  | .const => return some .const
  | .captured | .self => return some .captured
  | _ => return none

/-- Where a value goes that is assigned to the member `d` of a script, a `k`. -/
def intoDecl (c : Cx) (g : Seg) (n : UInt32) (d : DeclId) (args : List View) : Judge St Into := do
  let some e ← decl? d | .stop (.syntax n)
  let some k := e.parent | .stop (.syntax n)
  let some o ← decl? k | .stop (.syntax n)
  let C : Ty := if o.kind == .iface then .iface k (args.map TyN.ty) else .cls (.script k) (args.map TyN.ty)
  let t := (← Read.typeAt d .value args).ty
  match e.kind with
  | .field =>
    if g.on.isNone then refuse c n .structSelf
    let mut ps := []
    for f in ← .fact (.members k) do
      if let some e ← decl? f then
        if let (.field, some x) := (e.kind, e.name) then ps := ps ++ [(x, (← Read.typeAt f .value args).ty)]
    let some x := e.name | .stop (.syntax n)
    return .field (.struct_ k (args.map TyN.ty)) x ps
  | .var =>
    if o.kind == .iface then
      if e.annotations.contains Front.Word.readonly then refuse c n .readonly
      return .setter d k C t
    let own ← Read.isOwn (.decl d args) g.on g.own
    let direct ← if (e.getter.isSome || e.setter.isSome) && own then Read.isAccessor c.site d k e else pure false
    if e.static then
      let ensure := if (← around c.site.decl).contains k then none else some C
      if !direct then if let some (f, way) ← Read.staticAccessor d k args e true then return .staticSet f way ensure t
      return .static d ensure t
    if e.setter.isSome && !direct then return .setter d k C t
    return .slot d k C t
  | _ => refuse c n .const

/-- Where a value goes that is assigned to what `g` stands for. `n` is where an error stands. -/
def into (c : Cx) (g : Seg) (n : UInt32) : Judge St Into := do
  if let (some e, some on) := (← elementOf c g, g.on) then
    if ← isConst on then refuse c on .const
    if let some f := e.write then return .inside e f
    if let some f := e.anew then return .element e f
    refuse c n .string
  match ← look (.thing g.node) with
  | .local x =>
    if let some why ← fixed x then refuse c n why
    return .local_ x
  | .decl d args => intoDecl c g n d args
  | .host (.builtin b) x (.prop t ..) => return .part _ _ (Builtin.Host.member b (← .fact (.text x)) t.ty).2
  | .host (.cls _) _ (.prop _ none ..) => refuse c n .readonly
  | .host (.cls (.engine k)) x (.prop _ (some t) _ set index _) => return .host (← Engine.setter k x t set index)
  -- Of a script in another language (§7.3.1).
  | .host (.cls _) _ (.prop ..) => Check.unwritten "engine" (c.at_ n)
  | _ => refuse c n .const

/-- The type that a value has to have to be assigned to `g`. If there is none, `chain` reports that at
`n`. -/
def wants (c : Cx) (g : Seg) (n : UInt32) : Judge St View := do
  if let some e ← elementOf c g then return e.type
  if let .host _ _ (.prop t w ..) := ← look (.thing g.node) then return w.getD t
  let some f ← (found c g).silent | .stop (.here (c.at_ n))
  return f.type

/-- Where the new values go, for the last step first. `n` is the whole of what is assigned to, where
an error stands. Every value that is made anew needs a place to go to. -/
def chain (c : Cx) (n : UInt32) : List Seg → Judge St (List Into)
  | [] => refuse c n .temporary
  | g :: gs => do
    let i ← into c g n
    let back ← match i, gs with
      -- The container is a copy, which has to go back to where it is from.
      | .inside .., p :: _ => isLate c p
      | i, _ => pure i.anew
    if back then return i :: (← chain c n gs) else return [i]

/-! ## The code -/

/-- Another code for the value of the node `n`, whose type stays. -/
def remade (s : St) (n : UInt32) (a : Option Any) : St :=
  match s.slot n with
  | { got := .val t, worth, trace, path, goal, thing, callee, early, .. } =>
    s.put n { got := .val t, made := a.bind (·.2.checked t.ty), worth, trace, path, goal, thing, callee, early }
  | _ => s

theorem remade_at (s : St) (n : UInt32) (a : Option Any) (k : Key) : (remade s n a).at_ k = s.at_ k := by
  unfold remade
  split
  · rename_i h
    cases k <;> simp only [St.at_, St.slot_put]
    all_goals first
      | rfl
      | (split
         · rename_i c; subst c; rw [h]
         · rfl)
  · rfl

theorem remade_reports (s : St) (n : UInt32) (a : Option Any) : (remade s n a).reports = s.reports := by
  unfold remade; split <;> rfl

/-- The packed array of the property `x` of an interface: that of the object, if it keeps it, or none, and
then a copy is read later. -/
def half (c : Cx) (n : UInt32) : {t : View} → Load t → Option Any → W (Option Any)
  | t, .getter x k (.iface i as), some on => do
    if !Builtin.isPacked t.ty then return none
    let ⟨R, on⟩ ← Rows.place c.N (.iface i as) true (c.loc n) on
    let f : Form [R] (.option t.ty) := .if_ (.row (Rows.shares · x (.iface i as)) (.cons (.arg 0) .nil))
      (.row makeSome (.cons (.row (Rows.call x (.slot `get k (.iface i as)) (some R) { req := [], result := t.ty } []) (.cons (.arg 0) .nil)) .nil))
      (.row makeNone .nil)
    return some ⟨_, ← f.run c.N (c.loc n) (.cons on .nil)⟩
  | _, _, _ => return none

/-- The value of `l`. `early` is what `half` has read of it. -/
def later (c : Cx) (n : UInt32) (early on : Option Any) (vals : Array (Option Any)) : {t : View} → Load t → W (Option (Val t.ty))
  | t, .getter x k C => do
    let (some e, some on) := (early.bind (·.2.checked (.option t.ty)), on) | Read.Load.run c n on vals (t := t) (.getter x k C)
    let ⟨R, on⟩ ← Rows.place c.N C true (c.loc n) on
    let f : Form [.option t.ty, R] t.ty := .case (.arg 0) (fun _ => .option)
      (.cons (.row (Rows.call x (.slot `get k C) (some R) { req := [], result := t.ty } []) (.cons (.arg 1) .nil)) (.cons (.arg 2) .nil))
    some <$> f.run c.N (c.loc n) (.cons e (.cons on .nil))
  | _, l => l.run c n on vals

/-- What the code has found of `n` beside its value (`Slot.early`). -/
def halved (s : St) (n : UInt32) (a : Option Any) : St := s.put n { s.slot n with early := a }

theorem halved_at (s : St) (n : UInt32) (a : Option Any) (k : Key) : (halved s n a).at_ k = s.at_ k := by
  unfold halved
  cases k <;> simp only [St.at_, St.slot_put]
  all_goals first
    | rfl
    | (split
       · rename_i c; subst c; rfl
       · rfl)

/-- The key of the element `e` that `g` is, as the program writes it. -/
def keyOf (c : Cx) (v : DeclView) (s : St) (g : Seg) (e : Element) : W (Option (Val e.key)) := do
  if let some i := g.index then return (s.any i).bind (·.2.checked e.key)
  let (.ok (some x), _) := (keyText g).run v s | return none
  let (.ok h, _) := (asKey c g.node e.key).run v s | return none
  some <$> h.run c.N (c.loc g.node) (.lit _ (.str x) (← c.N.id (.builtin .string)))

section
variable (c : Cx) (locks : Bool) (v : DeclView)

/-- The value of `g`, and the key that was found for it if it `locks`. -/
def read (s : St) (g : Seg) (on : Option Any) : W (Option Any × Option Any) := do
  match (elementOf c g).run v s with
  | (.ok (some e), _) =>
    let (some on, some k) := (on, ← keyOf c v s g e) | return (none, none)
    let ⟨_, on⟩ ← Read.asIs c g.node e.of on
    let some on := on.checked e.of | return (none, none)
    let loc := c.loc g.node
    let some l := (if locks then e.lock else none)
      | return (none, some ⟨_, ← e.read.run c.N loc (.cons on (.cons k .nil))⟩)
    let k ← l.find.run c.N loc (.cons on (.cons k .nil))
    return (some ⟨_, k⟩, some ⟨_, ← l.read.run c.N loc (.cons on (.cons k .nil))⟩)
  | _ =>
    let (.ok (some f), _) := (do Read.valueOf c g.node (← look (.thing g.node)) g.on g.own : Judge St (Option Read.Found)).run v s
      | return (none, none)
    return (none, (← later c g.node (s.slot g.node).early on s.flow.vals f.load).map (Sigma.mk _))

def fillOne (s : St) (g : Seg) : St :=
  if (s.any g.node).isSome then s else
  let on := match g.on with | some m => s.any m | none => c.self
  let r := s.emit (read c locks v { s with code := {} } g on)
  let t := match r.1.1 with | some k => halved r.2 g.node (some k) | none => r.2
  remade t g.node r.1.2

theorem fillOne_same (s : St) (g : Seg) : (∀ k, (fillOne c locks v s g).at_ k = s.at_ k) ∧ (fillOne c locks v s g).reports = s.reports := by
  unfold fillOne
  split
  · exact ⟨fun _ => rfl, rfl⟩
  · dsimp only
    refine ⟨fun k => (remade_at _ _ _ k).trans ?_, (remade_reports _ _ _).trans ?_⟩ <;> split
    · exact halved_at _ _ _ k
    · rfl
    · rfl
    · rfl

theorem fill_same (gs : List Seg) (s : St) : (∀ k, (gs.foldl (fillOne c locks v) s).at_ k = s.at_ k) ∧
    (gs.foldl (fillOne c locks v) s).reports = s.reports := by
  induction gs generalizing s with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨a, b⟩ := fillOne_same c locks v s g
    obtain ⟨d, e⟩ := ih (fillOne c locks v s g)
    exact ⟨fun k => (d k).trans (a k), e.trans b⟩

end

/-- A step that only makes code, if `only` says so. -/
def codeIf (only : Judge St Bool) (run : DeclView → St → St)
    (same : ∀ v s, (∀ k, (run v s).at_ k = s.at_ k) ∧ (run v s).reports = s.reports) : Step where
  run v s := if (only.run v s).1 matches .ok true then run v s else s
  keeps {v w s t} _ l := by
    have pick {u : DeclView} (b : Prop) [Decidable b] (s : St) :
        (∀ k, (if b then run u s else s).at_ k = s.at_ k) ∧ (if b then run u s else s).reports = s.reports := by
      split
      · exact same u s
      · exact ⟨fun _ => rfl, rfl⟩
    have ⟨a, b⟩ := pick (u := v) ((only.run v s).1 matches .ok true) s
    have ⟨d, e⟩ := pick (u := w) ((only.run w t).1 matches .ok true) t
    exact ⟨fun k x h => (d k).trans (l.at_ k x ((a k).symm.trans h)), by rw [b, e]; exact l.reports⟩

/-- Reads the wholes among `gs` that nobody has read yet, from the outside in. With `locks`, the last
one is written behind that, under the key that was found. -/
def fill (c : Cx) (gs : List Seg) (locks : Bool) (only : Judge St Bool := pure true) : Step :=
  codeIf only (fun v s => gs.foldl (fillOne c locks v) s) (fun v => fill_same c locks v gs)

/-- What the code can read of `g` before what stands behind it. An object or a container is read here, and
so is a whole before it, where that is only looked into (§4.3.2 point 2). -/
def leadOne (c : Cx) (v : DeclView) (before : List Seg) (g : Seg) (s : St) : St :=
  let on (s : St) := match g.on with | some m => s.any m | none => c.self
  let load := (do Read.valueOf c g.node (← look (.thing g.node)) g.on g.own : Judge St (Option Read.Found)).run v s
  match ((isLate c g).run v s).1, load.1 with
  | .ok false, _ => fillOne c false v (before.foldl (fillOne c false v) s) g
  | .ok true, .ok (some f) =>
    if !isEither f.load then s else
    let s := before.foldl (fillOne c false v) s
    let (a, t) := s.emit (half c g.node f.load (on s))
    halved t g.node a
  | _, _ => s
where
  isEither : {t : View} → Load t → Bool
    | t, .getter _ _ (.iface ..) => Builtin.isPacked t.ty
    | _, _ => false

theorem leadOne_same (c : Cx) (v : DeclView) (before : List Seg) (g : Seg) (s : St) :
    (∀ k, (leadOne c v before g s).at_ k = s.at_ k) ∧ (leadOne c v before g s).reports = s.reports := by
  obtain ⟨a, b⟩ := fill_same c false v before s
  unfold leadOne
  dsimp only
  split
  · obtain ⟨d, e⟩ := fillOne_same c false v (before.foldl (fillOne c false v) s) g
    exact ⟨fun k => (d k).trans (a k), e.trans b⟩
  · split
    · exact ⟨fun _ => rfl, rfl⟩
    · exact ⟨fun k => (halved_at _ _ _ k).trans (a k), b⟩
  · exact ⟨fun _ => rfl, rfl⟩

/-- Reads of `g` what has to be read before what stands behind it. `before` leads to it. -/
def lead (c : Cx) (before : List Seg) (g : Seg) (only : Judge St Bool := pure true) : Step :=
  codeIf only (fun v s => leadOne c v before g s) (fun v => leadOne_same c v before g)

/-- The parts of a struct, with `a` for `x`. -/
def parts (c : Cx) (n : UInt32) (S : Ty) (old : Val S) (x : NameId) (a : Any) : (ps : List (NameId × Ty)) → W (Option (Vals (ps.map (·.2))))
  | [] => return some .nil
  | (y, t) :: ps => do
    let v ← if y = x then pure (a.2.checked t) else some <$> (Rows.field S t y c.N).run c.N (.cons old .nil) (c.loc n)
    let rest ← parts c n S old x a ps
    return do return .cons (← v) (← rest)

/-- A whole that is made for its place. No expression of the program has it, so it moves there. -/
def whole {t : Ty} (v : Val t) : Any := ⟨t, .ofVar' t { v.x with inner := true }⟩

/-- The type of what goes there. -/
def Into.takes (s : St) : Into → Option Ty
  | .local_ x => ((s.local x).type.toOption).map TyN.ty
  | .slot _ _ _ t | .setter _ _ _ t | .static _ _ t | .staticSet _ _ _ t | .part _ t _ => some t
  | .host p => some p.type.ty
  | .inside e _ | .element e _ => some e.type.ty
  | .field _ x ps => ps.lookup x

/-- `a` as a `t`: a test has taken off layers that the place still has (§4.3.2 point 2). The value as
the test has shown it comes back too, held by itself. -/
def under (c : Cx) (v : DeclView) (s : St) (loc : CoreK.Loc) (a : Any) (t : Ty) : W (Option (Any × Option Any)) := do
  if a.1 = t then return some (a, none)
  let (.ok (some h), _) := (convert { at_ := default, is := a.1, wants := t, Δ := c.Δ } a.1 t).run v s | return none
  let some b ← Step.into c.N "kept" loc none (some a) | return none
  if e : b.1 = a.1 then return some (⟨t, ← h.run c.N loc (e ▸ b.2)⟩, some b) else return none

/-- What a write leaves for the locals: the local that gets this whole, and what tests have shown of
paths that lead to what was written. -/
structure Anew where
  local_ : LocalId
  val    : Any
  shown  : List (Path × Any) := []

/-- A write whose code nobody can make. The code has a gap then, so no write goes without a word. -/
def lost {α : Type} (n : UInt32) (a : α) : W α := do
  modify (·.push (.run (.gap (.syntax n) [])))
  return a

/-- Writes `a`. If it makes the whole of a local anew, that is what comes back. -/
def write (c : Cx) (view : DeclView) (s : St) (shown : List (Path × Any)) : List Seg → List Into → Any → W (Option Anew)
  | g :: gs, i :: is, a => do
    let loc := c.loc g.node
    let some t := i.takes s | lost g.node none
    let some (a, was) ← under c view s loc a t | lost g.node none
    let shown := match was, (s.slot g.node).path with
      | some b, .ok (some p) => (p, b) :: shown
      | _, _ => shown
    let on := match g.on with | some m => s.any m | none => c.self
    let last (m : Any → W Unit) : W (Option Anew) := do
      match on with
      | some on => m on
      | none => lost g.node ()
      return none
    match i with
    | .local_ x => return some { local_ := x, val := a, shown }
    | .slot x k C t => last fun on => match a.2.checked t with
      | some v => Rows.write c.N x k C on v loc
      | none => lost g.node ()
    | .setter x k C t => last fun on => do
      let ⟨R, on⟩ ← Rows.place c.N C true loc on
      let some v := a.2.checked t | lost g.node ()
      let set := Rows.call x (.slot `set k C) (some R) { req := [t], result := .void } [t]
      match (s.slot g.node).early.bind (·.2.checked (.option t)) with
      | none => let _ ← (set c.N).run c.N (.cons on (.cons v .nil)) loc
      -- What the object keeps has been changed where it is.
      | some e =>
        let f : Form [.option t, R, t] .void := .case (.arg 0) (fun _ => .option)
          (.cons (.row set (.cons (.arg 1) (.cons (.arg 2) .nil))) (.cons .unit .nil))
        let _ ← f.run c.N loc (.cons e (.cons on (.cons v .nil)))
    | .static x ensure t =>
      if let some C := ensure then let _ ← (Rows.ensure C c.N).run c.N .nil loc
      let some v := a.2.checked t | lost g.node none
      Rows.writeStatic c.N x v loc
      return none
    | .staticSet f way ensure t =>
      if let some C := ensure then let _ ← (Rows.ensure C c.N).run c.N .nil loc
      let some v := a.2.checked t | lost g.node none
      let _ ← (Rows.call f way none { req := [t], result := .void } [t] c.N).run c.N (.cons v .nil) loc
      return none
    | .host p => last fun on => do
      let ⟨_, on⟩ ← Read.asIs c g.node p.on on
      let (some on, some v) := (on.checked p.on, a.2.checked p.type.ty) | lost g.node ()
      let _ ← p.form.run c.N loc (.cons on (.cons v .nil))
    | .inside e f =>
      let some on := on | lost g.node none
      let ⟨_, x⟩ ← Read.asIs c g.node e.of on
      let (some x, some v) := (x.checked e.of, a.2.checked e.type.ty) | lost g.node none
      -- What `fill` has read is written where it was found.
      let found := do return ((← e.lock).write, ← (← (s.slot g.node).early).2.checked e.key)
      let some (f, k) ← (match found with | some x => pure (some x) | none => do return (← keyOf c view s g e).map (f, ·)) | lost g.node none
      let _ ← f.run c.N loc (.cons x (.cons k (.cons v .nil)))
      if is.isEmpty then return none else write c view s shown gs is on
    | .element e f =>
      let some on := on | lost g.node none
      let (some x, some k, some v) := (on.2.checked e.of, ← keyOf c view s g e, a.2.checked e.type.ty) | lost g.node none
      write c view s shown gs is (whole (← f.run c.N loc (.cons x (.cons k (.cons v .nil)))))
    | .part R t f =>
      let some on := on | lost g.node none
      let (some x, some v) := (on.2.checked R, a.2.checked t) | lost g.node none
      write c view s shown gs is (whole (← f.run c.N loc (.cons x (.cons v .nil))))
    | .field S x ps =>
      let some old := on.bind (·.2.checked S) | lost g.node none
      let some vs ← parts c g.node S old x a ps | lost g.node none
      write c view s shown gs is (whole (← (Rows.make (ps.map (·.2)) S "").run c.N vs loc))
  | g :: _, [], _ => lost g.node none
  -- `chain` has no place for a whole that stands nowhere.
  | [], _, _ => lost 0 none

/-- What the code calls everything once `p` has the value `a`, where `x` is what the local has
then. What a test has shown of its other fields was read from the old value, so it gets copies of
its own. -/
def renew (c : Cx) (n : UInt32) (f : Flow) (p : Path) (new : Anew) : W Flow.Called := do
  let N := c.N
  let changed (q : Path) : Bool := q.local_ == p.local_ && p.fields.isPrefixOf q.fields
  let isOf (k : Kept) (x : Seen) : Bool := match x.val with | some v => (Meet.var v).isSome && Meet.var v == Meet.var k.val | none => false
  let anew (q : Path) : Option Any := (new.shown.find? (·.1 == q)).map (·.2)
  let mut kept ← Step.dropKept (fun k => k.root = p.local_ && (p.fields.isEmpty || f.shown.any fun x => (changed x.path || (anew x.path).isSome) && isOf k x)) f.kept
  let mut seen := []
  for x in f.shown do
    if changed x.path then continue
    if let some v := anew x.path then
      if N.owns v.1 then kept := kept.push { root := p.local_, val := v }
      seen := (x.path, v) :: seen
      continue
    match x.val with
    | some v =>
      if x.path.local_ == p.local_ && N.owns v.1 && !kept.any (isOf · x) then
        let own ← (← v.2.kept (c.loc n)).var N "kept"
        kept := kept.push { root := p.local_, val := ⟨_, own⟩ }
        seen := (x.path, (⟨_, own⟩ : Any)) :: seen
      else seen := (x.path, v) :: seen
    | none => pure ()
  let name := ((← get).vars[((f.vals.getD p.local_ none).bind Meet.var).elim 0 (·.toNat)]?).getD "x"
  let val ← Step.into N name (c.loc n) (f.vals.getD p.local_ none) (some new.val)
  return { vals := f.vals.put p.local_ val none, kept, seen := fun q => seen.lookup q }

/-- What is known once the path `root` has a value of which `held` is known. -/
def behind (root : Option Path) (held : Known Trace) (f : Flow) : Flow :=
  match root with
  | none => f
  | some p =>
    let g := f.forget fun q => q.local_ == p.local_ && p.fields.isPrefixOf q.fields
    if p.fields.isEmpty then g.give p.local_ { empty := .ok false, held } none else g

/-- The result of `op=` at `n` as the type that the target takes. A wrong one stands at the value on the
right, the node `e` (§3.5.5 point 3). -/
def result (c : Cx) (n e : UInt32) : Step :=
  .deliver n (α := fun s t => Build s t.ty) (fun s goal => (decide c.where_ s goal).moved (c.at_ n) (c.at_ e)) fun _ _ b p => b.run c.N c.loc p

/-- The value of the node `value` goes where `gs` leads, whose whole stands at `n`. `root` is the path
of what is written, if it can stand in a local. -/
def store (c : Cx) (n value : UInt32) (gs : List Seg) (root : Option Path) : Step where
  run v s :=
    let (is, ds) := (chain c n gs.reverse).run v s
    let held := Step.heldOf s value
    let bare := { s with code := {} }
    let r := s.emit do
      let some a := bare.any value | lost n (Meet.calledOn bare.flow)
      let .ok is := is | lost n (Meet.calledOn bare.flow)
      match ← write c v bare [] gs.reverse is a with
      | some new => renew c n bare.flow ((root.filter (·.local_ == new.local_)).getD { local_ := new.local_ }) new
      | none => return Meet.calledOn bare.flow
    (r.2.mapFlow fun f => (behind root held f).revalue r.1).say ds
  keeps {v w s t} h l := by
    refine St.Le.say ((l.emit _ _).mapFlow fun k => ?_) ((chain c n gs.reverse).quiet h l)
    refine Flow.Le.revalue ?_ _ _
    unfold behind
    split
    · exact k
    · split
      · exact (k.forget _).give _ (a := { empty := .ok false, held := Step.heldOf s value }) (b := { empty := .ok false, held := Step.heldOf t value })
          (fun _ e => e) (Step.heldOf_mono l value) _ _
      · exact k.forget _

end Place

open Syntax in
/-- The steps of what is assigned to, from the outside in. What stands before a call is read. -/
def Place.segs : Expr → List Seg
  | .paren _ e => segs e
  | .name l _ => [{ node := l.id, own := true }]
  | .postfix _ (.name b _) ls => go b.id [{ node := b.id, own := true }] ls
  | .postfix _ (.self _) (.member l _ :: ls) => go l.id [{ node := l.id, own := true }] ls
  | .postfix _ base ls => go base.id [] ls
  | _ => []
where
  go (on : UInt32) (before : List Seg) : List Link → List Seg
    | [] => before.reverse
    | .member l _ :: ls => go l.id ({ node := l.id, on := some on } :: before) ls
    | .subscript l e :: ls => go l.id ({ node := l.id, on := some on, index := some e.id } :: before) ls
    | k :: ls => go k.id [] ls

namespace Place
open Types CoreK Out
open Front (DeclView)
open Read (Load)

/-! ## Methods that change what they are called on (§4.3.2 point 3) -/

/-- The method that the next links call. -/
def calls : List Syntax.Link → Option NameId
  | .member _ (some x) :: .call .. :: _ => some x.name
  | _ => none

/-- The method `x` changes the container `t` that it is called on, as the engine describes it. The language
gives them no method of its own that does. -/
def changes (t : View) (x : NameId) : Judge St Bool := do
  let kind : Option Builtin := match t with
    | .array _ | .builtin .bareArray => some .bareArray
    | .dict .. | .builtin .bareDict => some .bareDict
    | .builtin b => if b.elem?.isSome then some b else none
    | _ => none
  let some b := kind | return false
  match ← .fact (.hostMember (.builtin b) x) with
  | some (_, .method f) => return f.changes
  | _ => return false

/-- A property of the engine gives a copy of its packed array, and one of an interface can. If a method
changes that, it is read behind the arguments and written back. Every other array is shared, and changes
where it is. -/
def isBorrowed {t : View} (l : Load t) : Bool := isCopy l && Builtin.isPacked t.ty

/-- The method `x` changes a copy that `g` gives. -/
def changesCopy (c : Cx) (g : Seg) (x : NameId) : Judge St Bool := do
  let some f ← Read.valueOf c g.node (← look (.thing g.node)) g.on g.own | return false
  if isBorrowed f.load then changes f.type x else return false

/-- Behind the call of the method `x` on `on`: nobody changes a constant (§3.5.5 point 1). -/
def unchanged (c : Cx) (on : UInt32) (x : NameId) : Step := .report do
  if ← isConst on then if ← changes (← look (.type on)) x then refuse c on .const

/-- Behind the call of the method `x` on what `g` gives: a copy that it has changed goes back to the
property. -/
def back (c : Cx) (g : Seg) (x : NameId) : Step where
  run v s :=
    let (is, ds) := (goes c g x).run v s
    let bare := { s with code := {} }
    let r := s.emit (match is, bare.any g.node with
      | .ok [], _ => pure ()
      | .ok is, some a => do let _ ← write c v bare [] [g] is a
      | _, _ => lost g.node () : W Unit)
    r.2.say ds
  keeps h l := (l.emit _ _).say ((goes c g x).quiet h l)
where
  goes (c : Cx) (g : Seg) (x : NameId) : Judge St (List Into) := do
    if ← changesCopy c g x then chain c g.node [g] else return []

end Place

/-- The operator of `op=`. -/
def Place.operator : SyntaxKinds.AssignOp → Option SyntaxKinds.BinaryOp
  | .equal => none
  | .plusEqual => some .add
  | .minusEqual => some .subtract
  | .starEqual => some .multiply
  | .starStarEqual => some .power
  | .slashEqual => some .divide
  | .percentEqual => some .modulo
  | .ampersandEqual => some .bitAnd
  | .pipeEqual => some .bitOr
  | .caretEqual => some .bitXor
  | .shiftLeftEqual => some .shiftLeft
  | .shiftRightEqual => some .shiftRight

end Check
