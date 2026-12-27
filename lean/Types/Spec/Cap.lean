module

public import Types.Ty

public section

/-
What a type can do that a constraint can ask for (§3.6.1), and which value
types can be built at all (§3.6.2).
-/

namespace Types

/-! ## Tables of built-in types and enums -/

/-- The element type of a packed array (03:271). -/
@[expose] def Builtin.elem? : Builtin → Option Builtin
  | .packedByteArray | .packedInt32Array | .packedInt64Array => some .int
  | .packedFloat32Array | .packedFloat64Array => some .float
  | .packedStringArray => some .string
  | .packedVector2Array => some .vector2
  | .packedVector3Array => some .vector3
  | .packedVector4Array => some .vector4
  | .packedColorArray => some .color
  | _ => none

/-- Kinds with an order of their own (03:246): the non-object kinds for which
the engine registers `<` (engine 6b1d992 core/variant/variant_op.cpp:731-744),
and packed arrays of them. The engine also orders a bare `Array`; its elements
are `Variant`s, which have no order (03:222). -/
def Builtin.ordered (b : Builtin) : Bool :=
  match b.elem?.getD b with
  | .bool | .int | .float | .string | .stringName | .rid
  | .vector2 | .vector2i | .vector3 | .vector3i | .vector4 | .vector4i => true
  | _ => false

/-- Kinds whose values the engine's dictionary tells apart exactly as the
language does (06:35-39). It compares scalars and math values part by part,
with NaN equal to NaN and 0.0 to -0.0 (engine 6b1d992
core/variant/variant.cpp:3171-3190, 3209). A bare `Callable` is compared by
the host in both places: a function of the language keeps its identity in the
one it crosses as (06:95), and one made from a name finds its method at each
call, whichever script the object has.

A bare `Signal` is not here: object and name do not tell a script's signal
from the one after the script was attached again (06:38). Nor is a container,
which would have to stay frozen while the host holds it. -/
def Builtin.hostKey (b : Builtin) : Bool :=
  match b with
  | .bareArray | .bareDict | .bareSignal => false
  | _ => b.elem?.isNone

/-- The type of a struct's field. An undeclared field has the type that has no
values and no capability. -/
def Hier.fieldTy (H : Hier) (s : DeclId) (f : NameId) : Ty := (H.fieldTy? s f).getD .void

def EnumCases.isPlain : EnumCases → Bool
  | .plain _ => true
  | .payload _ => false

/-- An enum without payloads: numbered cases of a script, or the engine's. -/
def Hier.isPlainEnum (H : Hier) : EnumRef → Bool
  | .script d => (H.enum? d).any (·.cases.isPlain)
  | .engine o n => (H.engineEnum? o n).isSome

/-- 02:76. -/
def Hier.enumHasZero (H : Hier) : EnumRef → Bool
  | .script d =>
    match H.enum? d with
    | some ⟨_, .plain cs⟩ => cs.any fun c => H.caseNumber? d c == some 0
    | _ => false
  | .engine o n => (H.engineEnum? o n).any (·.hasZero)

/-! ## Capabilities as sets of needs (03:297-312)

`Needs H P t r`: giving `t` the capability `P` needs `r`, which is a
capability of a type parameter or something no type can give. The relation is
the least one closed under the rules, which is the text's "start from the
empty set of needs and substitute until nothing changes" (03:309): a
declaration that mentions itself adds only what a finite path through its
fields reaches. `Has` then asks the environment for every need. -/

/-- The five capabilities, and three facts about a representation that their
rules use. -/
inductive Facet where
  /-- Has a default value (02:69-78). -/
  | default
  /-- Values of the type are ordered (03:246). -/
  | ord
  /-- `native`: crosses to the host as it is (06:10-22). -/
  | native
  /-- `data`: can be encoded and decoded (06:110-117). -/
  | data
  /-- `keyDomain`: can be the key of a dictionary shared with the host
  (06:35-40). -/
  | key
  /-- Can be the element, key or value of a container shared with the host
  (06:18). -/
  | elem
  /-- A reference to an object, not nullable. -/
  | object
  /-- No value crosses as `NIL` (06:17, 03:308). -/
  | notNil
  deriving DecidableEq, Repr, Inhabited

def Cap.facet : Cap → Facet
  | .default => .default
  | .ord => .ord
  | .native => .native
  | .toVariant => .data
  | .nativeKey => .key

/-- What a capability asks of a type, looking at its outermost shape only. -/
inductive Ask where
  /-- No type of this shape has it. -/
  | no
  /-- These capabilities of these parts, all of them. -/
  | parts (ps : List (Facet × Ty))
  /-- The same capability of every field of a declaration, whose parameters
  `ps` stand for `args`. Each type is computed when it is asked for, so that
  a decision can stop at the first field that lacks the capability. -/
  | fields (ps : List TypeParam) (args : List Ty) (tys : List (Unit → Ty))

/-- All fields of a struct, or of all cases of an enum. -/
def Hier.askFields (H : Hier) : Ty → Ask
  | .struct_ s args =>
    match H.struct? s with
    | some e => .fields e.typeParams args (e.fields.map fun f _ => H.fieldTy s f.name)
    | none => .no
  | .enum_ (.script d) args =>
    match H.enum? d with
    | some ⟨ps, .payload cs⟩ => .fields ps args (cs.flatMap fun c => c.2.map fun f _ => f.2)
    | _ => .no
  | _ => .no

def yes : Ask := .parts []
def ask (b : Bool) : Ask := if b then yes else .no

/-- What a sync function crosses with (06:19). `void` only says that there is
no result (06:10). -/
def funcParts (ps qs : List Ty) (r : Option Ty) (t : Ty) : List (Facet × Ty) :=
  (ps ++ qs ++ r.toList ++ if t = .void then [] else [t]).map (.native, ·)

/-- The table of §3.6.1. A parameter asks for nothing here; `Needs.param`
turns the question into a need. -/
def Hier.asks (H : Hier) : Facet → Ty → Ask
  | _, .param _ => yes
  | .default, .variant | .default, .builtin _ | .default, .option _
  | .default, .array _ | .default, .dict _ _ => yes
  | .default, .enum_ e _ => ask (H.enumHasZero e)
  | .default, .struct_ s _ => ask ((H.struct? s).any (·.fields.all (·.hasDefault)))
  | .default, _ => .no
  | .ord, .builtin b => ask b.ordered
  | .ord, .enum_ e args => if H.isPlainEnum e then yes else H.askFields (.enum_ e args)
  | .ord, .struct_ s args => H.askFields (.struct_ s args)
  | .ord, .option t | .ord, .array t => .parts [(.ord, t)]
  | .ord, .result s t => .parts [(.ord, s), (.ord, t)]
  | .ord, .record _ ts => .parts (ts.map (.ord, ·))
  | .ord, _ => .no
  -- A nullable part of a container must be an object: the container's label
  -- has no other room for an empty value.
  | .elem, .option t | .key, .option t => .parts [(.object, t)]
  | .native, .variant | .elem, .variant => yes
  | .native, .builtin _ | .elem, .builtin _ => yes
  | .native, .option t => .parts [(.native, t), (.notNil, t)]
  | .native, .array t | .elem, .array t => .parts [(.elem, t)]
  | .native, .dict k v | .elem, .dict k v => .parts [(.elem, k), (.elem, v), (.key, k)]
  | .key, .builtin b => ask b.hostKey
  | .native, .cls _ _ | .elem, .cls _ _ | .key, .cls _ _ | .object, .cls _ _ | .data, .cls _ _ => yes
  | .native, .iface _ _ | .elem, .iface _ _ | .key, .iface _ _ | .object, .iface _ _
  | .data, .iface _ _ => yes
  | .native, .packedScene _ | .elem, .packedScene _ | .key, .packedScene _
  | .object, .packedScene _ | .data, .packedScene _ => yes
  | .native, .enum_ e _ | .elem, .enum_ e _ | .key, .enum_ e _ => ask (H.isPlainEnum e)
  | .native, .func false ps qs r t | .elem, .func false ps qs r t | .key, .func false ps qs r t
  | .data, .func false ps qs r t => .parts (funcParts ps qs r t)
  -- A typed signal crosses only when its source is known to be the host's or
  -- `@reflect` (06:20), which its type does not say: `ToHost`.
  | .native, _ | .elem, _ | .key, _ | .object, _ => .no
  | .data, .variant | .data, .builtin _ => yes
  | .data, .option t | .data, .array t => .parts [(.data, t)]
  | .data, .dict s t | .data, .result s t => .parts [(.data, s), (.data, t)]
  | .data, .enum_ e args => if H.isPlainEnum e then yes else H.askFields (.enum_ e args)
  | .data, .struct_ s args => H.askFields (.struct_ s args)
  | .data, .signal _ ps => .parts (ps.map (.native, ·))
  | .data, _ => .no
  | .notNil, .void | .notNil, .variant | .notNil, .option _ => .no
  | .notNil, _ => yes

inductive Need where
  /-- Nothing meets it. -/
  | never
  | of (p : TypeParamId) (P : Facet)
  deriving DecidableEq, Inhabited

inductive Needs (H : Hier) : Facet → Ty → Need → Prop where
  | never {P : Facet} {t : Ty} : H.asks P t = .no → Needs H P t .never
  | param (P : Facet) (p : TypeParamId) : Needs H P (.param p) (.of p P)
  | part {P Q : Facet} {t u : Ty} {ps : List (Facet × Ty)} {r : Need} :
      H.asks P t = .parts ps → (Q, u) ∈ ps → Needs H Q u r → Needs H P t r
  | field {P : Facet} {t : Ty} {ps : List TypeParam} {args : List Ty}
      {tys : List (Unit → Ty)} {f : Unit → Ty} :
      H.asks P t = .fields ps args tys → f ∈ tys → Needs H P (f ()) .never → Needs H P t .never
  /-- A field needs `Q` of the parameter `p`, so the type argument at `p` must
  have it. -/
  | arg {P Q : Facet} {t : Ty} {ps : List TypeParam} {args : List Ty}
      {tys : List (Unit → Ty)} {f : Unit → Ty} {p : TypeParamId}
      {r : Need} :
      H.asks P t = .fields ps args tys → f ∈ tys → Needs H P (f ()) (.of p Q) →
      Needs H Q ((Subst.of ps args).get p) r → Needs H P t r

/-- What a constraint proves of every type that meets it (02:315). A class or
an interface is an object. A key of a shared dictionary is stored in it, so it
is an element and crosses; what crosses can be encoded (06:112-115). `Native`
does not make an element: `int?` crosses, `Array[int?]` does not. -/
@[expose] def Bound.Grants (b : Bound) : Facet → Prop
  | .default => .default ∈ b.caps
  | .ord => .ord ∈ b.caps
  | .native => .native ∈ b.caps ∨ .nativeKey ∈ b.caps ∨ b.uppers ≠ []
  | .data => .toVariant ∈ b.caps ∨ .native ∈ b.caps ∨ .nativeKey ∈ b.caps ∨ b.uppers ≠ []
  | .key | .elem => .nativeKey ∈ b.caps ∨ b.uppers ≠ []
  | .object | .notNil => b.uppers ≠ []

def Env.Grants (Δ : Env) : Need → Prop
  | .never => False
  | .of p P => ∃ b, Δ.bound? p = some b ∧ b.Grants P

/-- `t` has the capability `P` for every choice of the parameters of `Δ`. -/
def Has (H : Hier) (Δ : Env) (P : Facet) (t : Ty) : Prop :=
  ∀ r, Needs H P t r → Δ.Grants r

/-! ## Finite values (§3.6.2) -/

/-- Shapes that have a value built in one step (03:315). -/
def Ty.isLeaf : Ty → Bool
  | .builtin _ | .variant | .cls _ _ | .iface _ _ | .packedScene _ | .option _ | .array _
  | .dict _ _ | .task _ | .settled _ | .func .. | .signal .. => true
  | _ => false

/-- A value of `t` can be built in finitely many steps, given values of the
parameters in `Φ` (03:315). It is the least such relation, which is the text's
"start from false and iterate".

A place that builds a value checks the types of the branch it builds. It
takes every parameter in scope for `Φ`: the body gets values of such a type
only from its caller, already built. A constraint says nothing about this:
`Default` holds for a struct whose only field has its own type. -/
inductive Finite (H : Hier) (Φ : TypeParamId → Prop) : Ty → Prop where
  | leaf {t : Ty} : t.isLeaf = true → Finite H Φ t
  | param {p : TypeParamId} : Φ p → Finite H Φ (.param p)
  | ok {s t : Ty} : Finite H Φ s → Finite H Φ (.result s t)
  | err {s t : Ty} : Finite H Φ t → Finite H Φ (.result s t)
  | record {ns : List NameId} {ts : List Ty} :
      (∀ t ∈ ts, Finite H Φ t) → Finite H Φ (.record ns ts)
  | struct_ {s : DeclId} {args : List Ty} {e : StructEntry} :
      H.struct? s = some e →
      (∀ f ∈ e.fields, Finite H Φ ((H.fieldTy s f.name).subst (.of e.typeParams args))) →
      Finite H Φ (.struct_ s args)
  | plain {e : EnumRef} {args : List Ty} :
      H.isPlainEnum e = true → Finite H Φ (.enum_ e args)
  | case {d : DeclId} {args : List Ty} {ps : List TypeParam}
      {cs : List (NameId × List (NameId × Ty))} {c : NameId × List (NameId × Ty)} :
      H.enum? d = some ⟨ps, .payload cs⟩ → c ∈ cs →
      (∀ f ∈ c.2, Finite H Φ (f.2.subst (.of ps args))) →
      Finite H Φ (.enum_ (.script d) args)

end Types
