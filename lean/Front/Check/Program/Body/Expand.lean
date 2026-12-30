module

public import Front.Check.Chosen
public import Front.Check.Program.Body.Order

public section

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

variable (items : List Choice.ItemConversion) (hasDefault : Ty → Bool) (initialFor : (t : Ty) → Option (Form [] t))

def item? (s t : Ty) : Option (Form [s] t) :=
  items.findSome? fun x =>
    if h : x.source = s ∧ x.target = t then some (h.1 ▸ h.2 ▸ x.form) else none

def body? (t : Ty) : (ps : List Ty) → Lean.Name → Option (Form ps t)
  | [.array u], `array.sort => giving t (sortArray u)
  | [.array u, _], `array.sort_custom => exactBody t (customSort u)
  | [.array u, _, _, .builtin .bool], `array.bsearch_custom => exactBody t (customSearch u)
  | [.array u, _, .builtin .int], `array.find_custom => exactBody t (customFind u false)
  | [.array u, _, .builtin .int], `array.rfind_custom => exactBody t (customFind u true)
  | [.dict k v], `dict.sort => giving t (sortTable k v)
  | [.array u, .builtin .bool], `array.extreme => giving t (extreme u)
  | [.array u, _, .builtin .bool], `array.bsearch => exactBody t (boundary u)
  -- pick_random must fail before consuming randomness on an empty array.
  | [.builtin .int], `rand.below =>
    giving t (require (lt (.int 0) (.arg 0)) "EmptyContainer" (of1 Library.rand_below (.arg 0)))
  | [.array u, .builtin .int], `array.item => giving t (of2 (arrayRead u) (.arg 0) (.arg 1))
  | [.array u], `array.reverse => giving t (reorder u false)
  | [.array u], `array.shuffle => giving t (reorder u true)
  | [.array u, .builtin .int], `array.resize => do
    -- Growing asks an open type for its default once it is known (§4.5.1).
    let initial ← if hasDefault u || (u matches .param _) then some <$> initialFor u else pure none
    giving t (resize u initial)
  | [.array u, _], `array.fill => exactBody t (fill u)
  | [.array u, _], `array.map => do
    let .array v := t | none
    exactBody t (mapArray u v)
  | [.array u, _], `array.filter => exactBody t (filterArray u)
  | [.array u, _], `array.any => exactBody t (untilAnswer u true)
  | [.array u, _], `array.all => exactBody t (untilAnswer u false)
  | [.array u, _, v], `array.reduce => exactBody t (reduceArray u v)
  | [.array u, _], `array.reduce_first => exactBody t (reduceFirst u)
  | [.array u, _], `array.concat => exactBody t (concatenate (s := u) (u := u) (.arg 0) false)
  | [.array .variant], `value.deep_copy => giving t (deepCopy .variant)
  | [.array u, .array s], `array.assign => do giving t (transfer (← item? items s u) true)
  | [.array u, .array s], `array.append_array => do giving t (transfer (← item? items s u) false)
  | [.dict k v, _], `dict.has_all => exactBody t (hasAll k v)
  | [.builtin .bareDict, .builtin .bareArray], `dict.raw.has_all => exactBody t bareHasAll
  | [.builtin .bareDict], `dict.size => giving t (of1 (⟨`Dictionary.size⟩ : Row [.builtin .bareDict] int) (.arg 0))
  | [.dict k v, s], `dict.find_key => giving t (findKey (tableKeys k v) (of1 (Library.dict_values k v) (.arg 0)) s)
  | [.builtin .bareDict, s], `dict.find_key => giving t (findKey bareKeys (of1 asArray (of1 Library.dict_raw_values (.arg 0))) s)
  | [.dict k v, _], `dict.get_or_add => do exactBody t (getOrAdd k v (← initialFor v))
  | [.dict k v, _, _], `dict.get_or_put => exactBody t (getOrPut k v)
  | [d, src, .builtin .bool], `dict.merge => do
    let ⟨k, v, dest⟩ ← destination? d
    let ⟨j, w, source⟩ ← entries? src
    giving t (merge dest source (← item? items j k) (← item? items w v) false)
  | [d, src], `dict.assign => do
    let ⟨k, v, dest⟩ ← destination? d
    let ⟨j, w, source⟩ ← entries? src
    giving t (assignTable dest source (← item? items j k) (← item? items w v))
  | [.builtin .int, .builtin .int, .builtin .int], `array.range => giving t materializedRange
  | [.array u, .builtin .int, .builtin .int, .builtin .int, .builtin .bool], `array.slice => giving t (slice u)
  | [.array u, s, .builtin .int], `array.find => giving t (arrayFind u s false)
  | [.array u, s, .builtin .int], `array.rfind => giving t (arrayFind u s true)
  | [.array u, s], `array.count => giving t (arraySearch u s fun v => count (array v) s)
  | [.array u, s], `array.erase => giving t (arraySearch u s fun v => erase v s)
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

/-- A bare operand is a view at its use, not a typed container in a
temporary. A bare dictionary can even have keys that a typed dictionary
cannot share with the host (§6.1.2). Local bindings keep their indices. -/
def expand {Γ : List Ty} {t : Ty} (Δ : List Ty) : Form Γ t → Option (Form Δ t)
  | .arg i _ => seen Δ i t
  | .initial d args => some (.initial d args)
  | .closedEnum d n => some (.closedEnum d n)
  | .int n => some (.int n)
  | .float x => some (.float x)
  | .bool b => some (.bool b)
  | .text x k => some (.text x k)
  | .unit => some .unit
  | .row r es => do
    let xs ← expandAll Δ es
    let ⟨ps, ys⟩ := operands xs
    return match body? items hasDefault initialFor t ps r.name with
      | some body => .on ys body
      | none => .row r xs
  | .call f es => return .call (← expand Δ f) (← expandAll Δ es)
  | .case e tags arms => return .case (← expand Δ e) tags (← expandArms Δ arms)
  | .keep a b => return .keep (← expand Δ a) (← expand (Δ ++ [_]) b)
  | .on es f => do
    let ⟨ps, ys⟩ := operands (← expandAll Δ es)
    return .on ys (← expand ps f)
  | .scope a => return .scope (← expand Δ a)
  | .seq a b => return .seq (← expand Δ a) (← expand Δ b)
  | .loop (state := ts) init test step done => do
    return .loop (← expandAll Δ init) (← expand (Δ ++ ts) test) (← expandAll (Δ ++ ts) step) (← expand (Δ ++ ts) done)
  | .number a => return .number (← expand Δ a)
  | .openEnum a => return .openEnum (← expand Δ a)

def expandAll {Γ ts : List Ty} (Δ : List Ty) : Forms Γ ts → Option (Forms Δ ts)
  | .nil => some .nil
  | .cons x xs => return .cons (← expand Δ x) (← expandAll Δ xs)

def expandArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} (Δ : List Ty) :
    FormArms Γ tags t → Option (FormArms Δ tags t)
  | .nil => some .nil
  | .cons (ps := ps) x xs => return .cons (← expand (Δ ++ ps) x) (← expandArms Δ xs)
  | .raise k xs => return .raise k (← expandArms Δ xs)
  | .raiseWith (ps := ps) k e xs => return .raiseWith k (← expand (Δ ++ ps) e) (← expandArms Δ xs)

end
end Check.Builtin.Container
