import Front.Check.Chosen
import Front.Check.Program.Body.Order

/- A library call can occur inside another operation. Instantiate its body
with the chosen operand types before handing the form to emission. The
constant evaluator keeps the original rows and their folding rules. -/

namespace Check.Builtin.Container
open Types

def giving {ps : List Ty} {t : Ty} (want : Ty) (body : Form ps t) : Option (Form ps want) :=
  if h : t = want then some (h ▸ body) else none

/-- Only instantiate a same-type implementation when every argument has
the selected type. A cross-type transfer needs its own conversions. -/
def exactBody {ps qs : List Ty} {t : Ty} (want : Ty) (body : Form ps t) : Option (Form qs want) :=
  if h : ps = qs then giving want (h ▸ body) else none

variable (items : List Choice.ItemConversion)

def item? (s t : Ty) : Option (Form [s] t) :=
  items.findSome? fun x =>
    if h : x.source = s ∧ x.target = t then some (h.1 ▸ h.2 ▸ x.form) else none

def body? (t : Ty) : (ps : List Ty) → Lean.Name → Option (Form ps t)
  | [.array u], `array.sort => giving t (sortArray u)
  | [.dict k v], `dict.sort => giving t (sortTable k v)
  | [.array u, .builtin .bool], `array.extreme => giving t (extreme u)
  | [.array u, _, .builtin .bool], `array.bsearch => exactBody t (boundary u)
  -- pick_random must fail before consuming randomness on an empty array.
  | [.builtin .int], `rand.below =>
    giving t (require (lt (.int 0) (.arg 0)) "EmptyContainer" (of1 Library.rand_below (.arg 0)))
  | [.array u, .builtin .int], `array.item => giving t (of2 (arrayRead u) (.arg 0) (.arg 1))
  | [.array u], `array.reverse => giving t (reorder u false)
  | [.array u], `array.shuffle => giving t (reorder u true)
  | [.array u, .builtin .int], `array.resize => giving t (resize u)
  | [.array u, _], `array.fill => exactBody t (fill u)
  | [.array u, _], `array.concat => exactBody t (concatenate (s := u) (u := u) (.arg 0) false)
  | [.array .variant], `value.deep_copy => giving t (deepCopy .variant)
  | [.array u, .array s], `array.assign => do giving t (transfer (← item? items s u) true)
  | [.array u, .array s], `array.append_array => do giving t (transfer (← item? items s u) false)
  | [.dict k v, _], `dict.has_all => exactBody t (hasAll k v)
  | [.dict k v, s], `dict.find_key => giving t (findKey k v s)
  | [.dict k v, _], `dict.get_or_add => exactBody t (getOrAdd k v)
  | [.dict k v, _, _], `dict.get_or_put => exactBody t (getOrPut k v)
  | [.dict k v, .dict j w, .builtin .bool], `dict.merge => do
    giving t (merge (typedEntries j w) (← item? items j k) (← item? items w v) false)
  | [.dict k v, .dict j w], `dict.assign => do
    giving t (assignTable (typedEntries j w) (← item? items j k) (← item? items w v))
  | [.dict k v, .builtin .bareDict, .builtin .bool], `dict.merge => do
    giving t (merge bareEntries (← item? items .variant k) (← item? items .variant v) false)
  | [.dict k v, .builtin .bareDict], `dict.assign => do
    giving t (assignTable bareEntries (← item? items .variant k) (← item? items .variant v))
  | [.builtin .int, .builtin .int, .builtin .int], `array.range => giving t materializedRange
  | [.array u, .builtin .int, .builtin .int, .builtin .int, .builtin .bool], `array.slice => giving t (slice u)
  | [.array u, s, .builtin .int], `array.find => giving t (find (array u) s false)
  | [.array u, s, .builtin .int], `array.rfind => giving t (find (array u) s true)
  | [.array u, s], `array.count => giving t (count (array u) s)
  | [.array u, s], `array.erase => giving t (erase u s)
  | [.array u, .builtin .int], `array.pop => giving t (pop u)
  | [p, s, .builtin .int], `packed.find => do giving t (find (← packed p) s false)
  | [p, s, .builtin .int], `packed.rfind => do giving t (find (← packed p) s true)
  | [p, s], `packed.count => do giving t (count (← packed p) s)
  | _, _ => none

/-- Instantiate a row on the real dictionary when the only reason for
its view was to tell inference the types of its keys and values. -/
def operands {Γ : List Ty} : {ts : List Ty} → Forms Γ ts → (ps : List Ty) × Forms Γ ps
  | _, .nil => ⟨_, .nil⟩
  | _, .cons (t := .dict .variant .variant) (.row (ps := [.builtin .bareDict]) r (.cons x .nil)) xs =>
    let ⟨_, ys⟩ := operands xs
    if r.name == `view then ⟨_, .cons x ys⟩ else ⟨_, .cons (of1 r x) ys⟩
  | _, .cons x xs =>
    let ⟨_, ys⟩ := operands xs
    ⟨_, .cons x ys⟩

mutual

/-- Bind the operands once, including the defaults supplied by the entry.
An implementation only uses primitives or other bodies directly. -/
def expand {Γ : List Ty} {t : Ty} : Form Γ t → Form Γ t
  | .row r es =>
    let xs := expandAll es
    let ⟨ps, ys⟩ := operands xs
    match body? items t ps r.name with
    | some body => .on ys body
    | none => .row r xs
  | .case e tags arms => .case (expand e) tags (expandArms arms)
  | .seq a b => .seq (expand a) (expand b)
  | .keep a b => .keep (expand a) (expand b)
  | .on es f => .on (expandAll es) (expand f)
  | .scope a => .scope (expand a)
  | .call f es => .call (expand f) (expandAll es)
  | .number e => .number (expand e)
  | .openEnum e => .openEnum (expand e)
  | x => x

def expandAll {Γ ts : List Ty} : Forms Γ ts → Forms Γ ts
  | .nil => .nil
  | .cons x xs => .cons (expand x) (expandAll xs)

def expandArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : FormArms Γ tags t → FormArms Γ tags t
  | .nil => .nil
  | .cons x xs => .cons (expand x) (expandArms xs)
  | .raise k xs => .raise k (expandArms xs)
  | .raiseWith k e xs => .raiseWith k (expand e) (expandArms xs)

end
end Check.Builtin.Container
