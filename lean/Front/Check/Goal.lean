import Front.Check.State
import Front.Reads
import Front.Proof.Reads

/-
How a value of one type becomes one of another (§3.1.1), and the code of it.

`How s t` is what `Conv` allows, as data, with the types in its own type: whoever has one
can write the code, and there is no way to write it for other types (`How.run`). `convert`
finds it. It branches on nothing but the forms of the two types and on `⊑`, whose answer no
repair changes. That a type has a representation for the engine is demanded, since a yes
there may be no more than doubt (`Judge.demand`).
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## Rows of the library -/

/-- A request `name` for the types `types`, which lends the operands `lent`. Its text is
made when the row is new. -/
def ask {ps : List Ty} {r : Ty} (N : Names) (name : Lean.Name) (types : List Ty) (lent : List Nat := []) (fails : Bool := false)
    (yields : Bool := false) (moves : Bool := false) : Row ps r where
  lent
  moves
  op ps r w :=
    let (ts, w) := N.ids types w
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    match w.tables.requests.ids[key]? with
    | some i => (.ask i, w)
    | none =>
      let (ps, w) := ps w
      let (fault, t) := w.tables.named "Fault"
      let (i, requests) := t.requests.get key fun _ =>
        { name := name.toString, targs := ts.toArray, params := ps.toArray
          take := ((List.range ps.length).filter fun i => !lent.contains i && t.owns (ps.getD i 0)).toArray.map .ofNat
          borrows := (lent.filter fun i => t.owns (ps.getD i 0)).toArray.map .ofNat, yields
          replies := #[{ tag := "done", payload := #[r] }] ++
            if fails then #[{ tag := "failed", payload := #[fault], kind := .fault }] else #[] }
      (.ask i, { w with tables := { t with requests } })

/-- A primitive of Σ④, which only reads its operands. -/
def prim {ps : List Ty} {r : Ty} (N : Names) (name : Lean.Name) (types : List Ty := []) : Row ps r where
  lent := List.range ps.length
  op ps r w :=
    let (ts, w) := N.ids types w
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    match w.tables.prims.ids[key]? with
    | some i => (.row i, w)
    | none =>
      let (ps, w) := ps w
      let (i, prims) := w.tables.prims.get key fun _ => { name := name.toString, targs := ts.toArray, params := ps.toArray, result := r }
      (.row i, { w with tables := { w.tables with prims } })

namespace Row
variable {t a e : Ty}

/-- `s ⊑ t`, in some view of the project. No repair takes it back. -/
def _root_.Check.Above (s t : Ty) : Prop := ∃ (v : DeclView) (Δ : Env), keeps v.hier Δ s t = true

def view {s t : Ty} (_ : Above s t) : Row [s] t := { op := fun _ r => pure (.view r), moves := true }
def some : Row [t] (.option t) := { op := fun _ r => pure (.make r "Some"), moves := true }
def none : Row [] (.option t) := { op := fun _ r => pure (.make r "None"), moves := true }
def ok : Row [a] (.result a e) := { op := fun _ r => pure (.make r "Ok"), moves := true }
def err : Row [e] (.result a e) := { op := fun _ r => pure (.make r "Err"), moves := true }

end Row

/-! ## Conversions -/

inductive How : Ty → Ty → Type where
  | same {t : Ty} : How t t
  | up {s t : Ty} (h : Above s t) : How s t
  /-- By one row of the library, or by two. -/
  | row {s t : Ty} (r : Names → Row [s] t) : How s t
  | rows {s u t : Ty} (a : Names → Row [s] u) (b : Names → Row [u] t) : How s t
  /-- A new layer of `Option` goes around. -/
  | wrap {s t : Ty} (h : How s t) : How s (.option t)
  /-- The layer stays: `None` is `None`, and the value inside converts. -/
  | under {s t : Ty} (h : How s t) : How (.option s) (.option t)
  | result {a b e f : Ty} (h : How a b) (k : How e f) : How (.result a e) (.result b f)

def How.run (N : Names) (loc : Loc) : {s t : Ty} → How s t → Val s → W (Val t)
  | _, _, .same, v => pure v
  | _, _, .up h, v => (Row.view h).run N (.cons v .nil) loc
  | _, _, .row r, v => (r N).run N (.cons v .nil) loc
  | _, _, .rows a b, v => do (b N).run N (.cons (← (a N).run N (.cons v .nil) loc) .nil) loc
  | _, _, .wrap h, v => do Row.some.run N (.cons (← h.run N loc v) .nil) loc
  | _, _, .under h, v => v.cases N .option (loc := loc) <|
      .cons (fun .nil => block (Row.none.run N .nil loc) loc) <|
      .cons (fun (.cons x .nil) => block (do Row.some.run N (.cons (← h.run N loc x) .nil) loc) loc) .nil
  | _, _, .result h k, v => v.cases N .result (loc := loc) <|
      .cons (fun (.cons x .nil) => block (do Row.ok.run N (.cons (← h.run N loc x) .nil) loc) loc) <|
      .cons (fun (.cons x .nil) => block (do Row.err.run N (.cons (← k.run N loc x) .nil) loc) loc) .nil

/-- Numbers, vectors, enums and texts (§3.1.1 point 2). -/
def widen : (s t : Ty) → Judge St (Option (How s t))
  | .builtin .int, .builtin .float => return some (.row (prim · `floatOfInt))
  | .builtin .vector2i, .builtin .vector2 => return some (.row (prim · `Vector2.new.Vector2i))
  | .builtin .vector3i, .builtin .vector3 => return some (.row (prim · `Vector3.new.Vector3i))
  | .builtin .vector4i, .builtin .vector4 => return some (.row (prim · `Vector4.new.Vector4i))
  | .builtin .rect2i, .builtin .rect2 => return some (.row (prim · `Rect2.new.Rect2i))
  | .builtin .string, .builtin .stringName => return some (.row (ask · `text.name [] [0]))
  | .builtin .string, .builtin .nodePath => return some (.row (ask · `text.path [] [0]))
  | .builtin .stringName, .builtin .string => return some (.row (ask · `text.of_name [] [0]))
  | .builtin .nodePath, .builtin .string => return some (.row (ask · `text.of_path [] [0]))
  | .enum_ e as, .builtin .int => do
    if ← plain e then return some (.row (prim · `enum.int [.enum_ e as])) else return none
  | .enum_ e as, .builtin .float => do
    if ← plain e then return some (.rows (u := .builtin .int) (prim · `enum.int [.enum_ e as]) (prim · `floatOfInt)) else return none
  | _, _ => return none
where
  /-- Without fields, so that it is a number. -/
  plain (e : EnumRef) : Judge St Bool :=
    .walk (fun v => .ok (v.hier.isPlainEnum e)) fun m h => by
      rw [Front.plainEnum_same m e]; exact h

/-- What is known of the source, and the place where an error stands. -/
structure From where
  origin : Origin := {}
  at_    : Place
  Δ      : Env := []
  /-- The types as they are written, which the error names. -/
  is     : Ty
  wants  : Ty
  /-- A new layer of `Option` has gone around. -/
  spare  : Bool := false
  /-- A layer stays around, and none is new. A value that may be `NIL` cannot become a
  `Variant` in it: nothing would tell it from `None` (§3.1.1 point 3). -/
  tight  : Bool := false

/-- `s ⊑ t` (§2.6.2), which rests on the headers of the classes from `s` upwards. -/
def isAbove (Δ : Env) (s t : Ty) : Judge St (Option (PLift (Above s t))) :=
  .rests (Front.orderReads Δ s t) (fun v => if h : keeps v.hier Δ s t = true then some ⟨v, Δ, h⟩ else none) <| by
    have r := Front.keeps_reads Δ s t
    refine ⟨r.firm, fun m o => ?_⟩
    obtain ⟨a, b⟩ := r.same m o
    refine ⟨a, ?_⟩
    split <;> split <;> simp_all

/-- `t` has a representation for the engine. -/
def crosses (f : From) : List Ty → Judge St Unit
  | [] => pure ()
  | t :: ts => do
    .demand (Front.mayHave f.Δ .native t) (Front.mayHave_no · ·) (.mismatch f.is f.wants) f.at_
    crosses f ts

/-- The signal is known to be open to the host (§6.1.1). -/
def isOpen (f : From) : Judge St Unit :=
  if f.origin.signal = .host then pure () else .refuse (.mismatch f.is f.wants) f.at_

/-- To a type that only the engine reads (§3.1.1 point 5). -/
def deliver (f : From) : (s t : Ty) → Option (Judge St (How s t))
  | .variant, _ => none
  | .signal n ps, .variant => some do
    isOpen f
    crosses f ps
    return .row (ask · `variant.of [.signal n ps] [] true true true)
  | .option (.signal n ps), .variant => some do
    isOpen f
    crosses f ps
    return .row (ask · `variant.of [.option (.signal n ps)] [] true true true)
  | s, .variant => some do
    crosses f [s]
    if f.tight then .demand (Front.mayHave f.Δ .notNil s) (Front.mayHave_no · ·) (.mismatch f.is f.wants) f.at_
    return .row (ask · `variant.of [s] [] true true true)
  | .array a, .builtin .bareArray => some do
    crosses f [.array a]
    return .row (ask · `container.bare [.array a] [] true false true)
  | .dict k v, .builtin .bareDict => some do
    crosses f [.dict k v]
    return .row (ask · `container.bare [.dict k v] [] true false true)
  | .func a ps qs r u, .builtin .bareCallable => some do
    crosses f [.func a ps qs r u]
    return .row (ask · `func.to_callable [.func a ps qs r u] [] false false true)
  | .signal n ps, .builtin .bareSignal => some do
    isOpen f
    crosses f ps
    return .row (ask · `signal.to_raw [.signal n ps] [0] true)
  | _, _ => none

mutual

/-- The conversion from `s` to `t`, if the forms of the two allow one. `s` has `n` layers of
`Option` and `t` has `m`: where `m` is greater, a new one goes around, and else the
outermost of both stays (§3.1.1 point 3). So `None` of an `int?` is `Some(None)` as an
`int??`.

Not here yet: an open type parameter to `Variant?`, which the library decides by the type
that it stands for (`value.native_option`). It comes with the calls of its entries. -/
def convert (f : From) (s t : Ty) : Judge St (Option (How s t)) := do
  if e : s = t then return some (e ▸ .same)
  if let some ⟨h⟩ ← isAbove f.Δ s t then return some (.up h)
  forms f s t
termination_by (sizeOf t, 1)

def forms (f : From) (s t : Ty) : Judge St (Option (How s t)) :=
  match t with
  | .option t =>
    if s.peel.1 < t.peel.1 + 1 then do return (← convert { f with spare := true, tight := false } s t).map .wrap
    else match s with
      | .option s => do return (← convert { f with tight := !f.spare } s t).map .under
      | _ => return none
  | .result b g => match s with
    | .result a e => do
      let some h ← convert { at_ := f.at_, Δ := f.Δ, is := f.is, wants := f.wants } a b | return none
      let some k ← convert { at_ := f.at_, Δ := f.Δ, is := f.is, wants := f.wants } e g | return none
      return some (.result h k)
    | _ => return none
  | t => match deliver f s t with
    | some j => do return some (← j)
    | none => widen s t
termination_by (sizeOf t, 0)

end

end Check
