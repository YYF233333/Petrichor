/-
Run-time values.
-/
module

public import CoreK.Syntax

public section

namespace CoreK

/-- The three types of text. -/
inductive TextKind where
  | string | name | path
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A value is read by its type, which gives a sum's payload its arity. A closed
enum is a sum without payloads: its tag is the first name of its number, so
that two names of one number are one value. An open enum is its number, an
`int`. Values with an identity are that
identity alone: what an array, a dictionary, a
function value or a signal holds is in slots and with the host. -/
inductive Value where
  | int (v : Int64)
  | bool (b : Bool)
  | obj (id : UInt64)
  /-- A reference of a `bound` class: the object and the binding it was formed
  with (§8.2.2). `cls` is the class whose script the binding is of, whatever type
  the reference is seen at. It never changes, and `dispatch` goes by it. -/
  | bound (id : UInt64) (b : Nat) (cls : String := "")
  | fault (n : Nat)
  | reason (n : Nat)
  | site
  | ticket (n : Nat)
  /-- An execution context: `sync(i)` or `run(t)` (§8.2.1 point 6). -/
  | ctx (c : ExecCtx) (n : Nat)
  /-- The value of the empty product type `()`, which a zero-argument
  signal's ticket resumes with. -/
  | unit
  | empty
  | full (v : Value)
  /-- By the bits of its IEEE 754 binary64 form. -/
  | float (bits : UInt64)
  | text (k : TextKind) (s : String)
  /-- An array, dictionary, packed array, function value, signal or task. -/
  | handle (id : Nat)
  /-- A value the engine lays out and gives no identity (`Vector2`, `RID`), by its words. -/
  | engine (type : String) (words : List UInt64)
  /-- A product is its items in turn, closed by `unit`: `(a, b)` is `pair a (pair b unit)`. -/
  | pair (head tail : Value)
  /-- A sum, `T?` included: the tag and the product of its payload. -/
  | arm (tag : String) (payload : Value)
  /-- A value of a type that contains itself (`Program.boxed`), which an executor keeps in memory
  of its own: a product without a tag, or the arm of a sum. -/
  | node (tag : Option String) (payload : Value)
  /-- A `Variant` that holds `v`; `NIL` holds `unit`. An enum number in it is an `int`. -/
  | variant (v : Value)
  /-- `Seg[W]`: a product of any number of `W`s. -/
  | seg (items : Value)
  /-- `Type[T]`, by `T`'s text without type parameters. -/
  | type (text : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The object of this id is `RefCounted`: the engine sets the top bit of its id
(core/object/object.h:884-888; 6b1d992). -/
def isCounted (id : UInt64) : Bool := 0x8000000000000000 ≤ id

/-- What the value has to release when it is held, each as itself: a `RefCounted`
object, a text, whatever has an identity and is no object, and a `Variant`
and a `Seg` whole, which one request releases. Any other object is released by nobody, so
a `Node` seen as an `Object` comes with nothing here, though its type carries a
holding. A node contributes itself as well as what its parts have. -/
def Value.tokens : Value → List Value
  | .obj o | .bound o _ _ => if isCounted o then [.obj o] else []
  | .text k s => [.text k s]
  | .handle n => [.handle n]
  | .variant v => [.variant v]
  | .seg v => [.seg v]
  | .node tag v => .node tag v :: v.tokens
  | .full v | .arm _ v => v.tokens
  | .pair a b => a.tokens ++ b.tokens
  | _ => []

/-- What is released by taking a value apart. -/
def Value.shell : Value → List Value
  | .node tag v => [.node tag v]
  | _ => []

/-- The product of `vs`. -/
def Value.product : List Value → Value
  | [] => .unit
  | v :: vs => .pair v (product vs)

/-- The items of a product. -/
def Value.items : Value → List Value
  | .pair v w => v :: w.items
  | .node _ v => v.items
  | _ => []

/-- The object alone, without the binding a reference carries. -/
def Value.unbind : Value → Value
  | .bound o _ _ => .obj o
  | v => v

def Lit.value : Lit → Option Value
  | .int v => some (.int v)
  | .bool b => some (.bool b)
  | .loc _ => some .site
  | .float b => some (.float b)
  | .str s => some (.text .string s)
  | .name s => some (.text .name s)
  | .path s => some (.text .path s)
  | .none => Option.none

section
variable (types : Array TyNode)

/-- The type as text writes it. -/
def showTy (t : TyId) : String := go (types.size + 1) t
where
  go (fuel : Nat) (id : TyId) : String :=
    match fuel, types[id.toNat]? with
    | fuel + 1, some node =>
      let showTy := go fuel
      match node with
      | .named "Option" #[a] =>
        -- What a function or a prefix ends with would take the `?` for itself.
        match types[a.toNat]? with
        | some (.func ..) | some (.sum _ .storage) | some (.borrow _) | some (.exist ..) => "(" ++ showTy a ++ ")?"
        | _ => showTy a ++ "?"
      | .named n args => if args.isEmpty then n else n ++ "[" ++ ", ".intercalate (args.toList.map showTy) ++ "]"
      | .tuple es => "(" ++ ", ".intercalate (es.toList.map showTy) ++ ")"
      | .record fs => "(" ++ ", ".intercalate (fs.toList.map (field showTy)) ++ ")"
      | .sum _ .context => "Ctx"
      | .sum arms .storage => "Empty+" ++ showTy ((TyNode.sum arms .storage).stored?.getD noRef)
      | .sum arms .value =>
        if arms.isEmpty then "{ }" else
        "{ " ++ ", ".intercalate (arms.toList.map fun (g, fs) => g ++ "(" ++ ", ".intercalate (fs.toList.map (field showTy)) ++ ")") ++ " }"
      | .func ps opt rest res =>
        let ps := ps.toList.zipIdx.map fun (t, i) => showTy t ++ if ps.size ≤ i + opt.toNat then " =" else ""
        "func(" ++ ", ".intercalate (ps ++ (rest.map ("..." ++ showTy ·)).toList) ++ ") -> " ++ showTy res
      | .borrow a => "&" ++ showTy a
      | .exist x b => "%" ++ x ++ ". " ++ showTy b
    | _, _ => s!"?{id}"
  field (showTy : TyId → String) : String × TyId → String
    | (x, t) => if x.isEmpty then showTy t else x ++ ": " ++ showTy t
end

end CoreK
