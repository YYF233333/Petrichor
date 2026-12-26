import Front.Check.Program.Body.Batch

/- A library call can occur inside another operation. Instantiate its body
with the chosen operand types before handing the form to emission. The
constant evaluator keeps the original rows and their folding rules. -/

namespace Check.Builtin.Container
open Types

def giving {ps : List Ty} {t : Ty} (want : Ty) (body : Form ps t) : Option (Form ps want) :=
  if h : t = want then some (h ▸ body) else none

def body? (t : Ty) : (ps : List Ty) → Lean.Name → Option (Form ps t)
  | [.array u], `array.reverse => giving t (reorder u false)
  | [.array u], `array.shuffle => giving t (reorder u true)
  | [.array u, .builtin .int], `array.resize => giving t (resize u)
  | [.array u, v], `array.fill => if h : v = u then h.symm ▸ giving t (fill u) else none
  | [.array u, .array v], `array.concat => if h : v = u then h.symm ▸ giving t (concatenate u false) else none
  | [.array u, .array v], `array.assign => if h : v = u then h.symm ▸ giving t (transfer u true) else none
  | [.array u, .array v], `array.append_array => if h : v = u then h.symm ▸ giving t (transfer u false) else none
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

mutual

/-- Bind the operands once, including the defaults supplied by the entry.
An implementation only uses primitives or other bodies directly. -/
def expand {Γ : List Ty} {t : Ty} : Form Γ t → Form Γ t
  | .row (ps := ps) r es =>
    let xs := expandAll es
    match body? t ps r.name with
    | some body => .on xs body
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
