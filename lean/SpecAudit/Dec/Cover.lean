import Types.Dec.Cover
import CheckTotal

/-! When a `match` covers every value, on examples of 03 §3.8. -/

namespace SpecAudit.Dec.Cover
open Types Types.Match

/-- Example types. `tup` is a struct with these fields, `num n` an enum with `n`
cases, `wide n` an enum with `n` cases that have two `bool` fields each. -/
inductive Ex where
  | int | bool | chain | loop | never | void
  | num (n : Nat)
  | wide (n : Nat)
  | opt (t : Ex)
  | result (t e : Ex)
  | settled (t : Ex)
  | tup (ts : List Ex)

def number (i : Nat) : Tag := .number (Int64.ofNat i)
def caseTag (i : Nat) : Tag := .case ⟨0, UInt32.ofNat i⟩

def split : Split Ex
  | .int | .void => none
  | .bool => some [(.bool true, []), (.bool false, [])]
  -- `enum Chain { End, Link(tail: Chain) }`
  | .chain => some [(caseTag 0, []), (caseTag 1, [.chain])]
  -- `struct Loop: var next: Loop`
  | .loop => some [(.fields, [.loop])]
  -- `enum Never { Next(rest: Never) }`
  | .never => some [(caseTag 0, [.never])]
  | .num n => some ((List.range n).map fun i => (number i, []))
  | .wide n => some ((List.range n).map fun i => (caseTag i, [.bool, .bool]))
  | .opt t => some [(.none, []), (.some, [t])]
  | .result t e => some [(.ok, [t]), (.err, [e])]
  | .settled .void => some [(.finished, []), (.cancelled, [.int])]
  | .settled t => some [(.finished, [t]), (.cancelled, [.int])]
  | .tup ts => some [(.fields, ts)]

mutual
def same : Pat → Pat → Bool
  | .any, .any | .other, .other => true
  | .tag g ps, .tag h qs => g = h && sames ps qs
  | _, _ => false
def sames : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, q :: qs => same p q && sames ps qs
  | _, _ => false
end

/-- Branch `i` has the patterns `bs[i]`. -/
def ask (t : Ex) (bs : List (List Pat)) : Answer :=
  cover split t (bs.zipIdx.flatMap fun b => b.1.map (b.2, ·))

def covered (k : Nat) : Answer → Bool
  | .covered j => j == k
  | _ => false
def missing (v : Pat) : Answer → Bool
  | .missing w => same v w
  | _ => false
def large : Answer → Bool
  | .large => true
  | _ => false

abbrev o : Pat := .other
abbrev w : Pat := .any
abbrev yes : Pat := .tag (.bool true) []
abbrev no : Pat := .tag (.bool false) []
abbrev n (i : Nat) : Pat := .tag (number i) []
abbrev none_ : Pat := .tag .none []
abbrev some_ (p : Pat) : Pat := .tag .some [p]
abbrev ok (p : Pat) : Pat := .tag .ok [p]
abbrev err (p : Pat) : Pat := .tag .err [p]
abbrev s (ps : List Pat) : Pat := .tag .fields ps
abbrev c (i : Nat) (ps : List Pat) : Pat := .tag (caseTag i) ps

-- 03:405
#guard missing (s [yes, no]) (ask (.tup [.bool, .bool]) [[s [yes, yes]], [s [no, no]]])
#guard covered 3 (ask (.tup [.bool, .bool]) [[s [yes, yes]], [s [no, no]], [s [no, yes]], [s [yes, no]]])
#guard covered 1 (ask .chain [[c 0 []], [c 1 [w]]])
#guard missing (c 1 [c 1 [w]]) (ask .chain [[c 0 []], [c 1 [c 0 []]]])
#guard covered 2 (ask .chain [[c 0 []], [c 1 [c 0 []]], [c 1 [c 1 [w]]]])

-- 03:402: nothing, or only branches with a guard, cover no type, also one that
-- no value can be built of (03 §3.6.2). Its patterns are read like any other.
#guard missing w (ask .bool [])
#guard missing w (ask .loop [])
#guard missing w (ask .never [])
#guard covered 0 (ask .loop [[s [w]]])
#guard covered 0 (ask .loop [[s [s [w]]]])
#guard covered 0 (ask .never [[c 0 [c 0 [c 0 [w]]]]])
#guard missing (s [w]) (ask .loop [[s [o]]])
#guard missing (err w) (ask (.result .int .never) [[ok w]])

-- 03:396-398
#guard covered 1 (ask .bool [[yes], [no]])
#guard covered 0 (ask .bool [[yes, no]])
#guard covered 0 (ask .bool [[no, w]])
#guard covered 1 (ask .bool [[no], [w], [yes]])
#guard missing no (ask .bool [[yes]])
#guard missing yes (ask .bool [[no]])
#guard covered 1 (ask (.opt .int) [[none_], [some_ w]])
#guard missing (some_ w) (ask (.opt .int) [[none_]])
#guard missing none_ (ask (.opt .int) [[some_ w]])
#guard covered 2 (ask (.num 3) [[n 0], [n 2], [n 1], [n 0], [w]])
#guard missing (n 1) (ask (.num 3) [[n 2], [n 0]])
#guard missing (n 1) (ask (.num 4) [[n 0]])
#guard covered 1 (ask (.settled .void) [[.tag .cancelled [w]], [.tag .finished []]])
#guard missing (.tag .cancelled [w]) (ask (.settled .int) [[.tag .finished [w]]])

-- A branch that no value reaches because each value goes into an earlier one,
-- although the branches before do not cover the type, is not reported.
#guard covered 3 (ask (.opt .bool) [[some_ yes], [some_ yes], [none_], [some_ no], [w]])

-- 03:400: what proves nothing, also when the rest of the row does.
#guard missing w (ask .int [])
#guard missing w (ask .int [[o], [o]])
#guard covered 1 (ask .int [[o], [w], [w]])
#guard missing (some_ w) (ask (.opt .int) [[none_], [some_ o]])
#guard missing none_ (ask (.opt .int) [[some_ o]])
#guard missing (s [w, no]) (ask (.tup [.int, .bool]) [[s [w, yes]], [s [o, no]]])
#guard missing (s [w, w]) (ask (.tup [.int, .bool]) [[s [o, yes]], [s [o, no]]])
#guard covered 2 (ask (.tup [.int, .bool]) [[s [o, yes]], [s [w, no]], [s [w, yes]]])

-- Constants are split into cases: `null`, `Some(None)`, `true` on a `bool??`.
#guard missing (some_ (some_ no)) (ask (.opt (.opt .bool)) [[none_], [some_ none_], [some_ (some_ yes)]])
#guard covered 3 (ask (.opt (.opt .bool)) [[none_], [some_ none_], [some_ (some_ yes)], [some_ (some_ no)]])
#guard missing (some_ (err w)) (ask (.opt (.result .int .int)) [[none_], [some_ (ok w)]])
#guard missing (ok (some_ no)) (ask (.result (.opt .bool) .int) [[err w], [ok none_], [ok (some_ yes)]])

-- The first one that is missing: `_` before a case, then the declaration's
-- order, then the parts from the left.
#guard missing (s [w, no]) (ask (.tup [.bool, .bool]) [[s [yes, yes]], [s [no, yes]]])
#guard missing (s [w, w, no]) (ask (.tup [.bool, .bool, .bool]) [[s [w, yes, yes]], [s [w, no, yes]]])
#guard missing (s [w, no]) (ask (.tup [.bool, .bool]) [[s [yes, yes]], [s [w, yes]]])
#guard missing (s [no, w]) (ask (.tup [.bool, .bool]) [[s [yes, w]]])
#guard missing (s [w, n 1]) (ask (.tup [.num 3, .num 3]) [[s [n 0, w]], [s [w, n 0]], [s [n 1, n 2]]]) == false
#guard missing (s [n 1, n 1]) (ask (.tup [.num 3, .num 3]) [[s [n 0, w]], [s [w, n 0]], [s [n 1, n 2]]])
#guard missing (c 1 [w, no]) (ask (.wide 3) [[c 0 [w, w]], [c 1 [w, yes]]])

-- Structs without a field, and several fields of one struct.
#guard covered 0 (ask (.tup []) [[s []]])
#guard missing w (ask (.tup []) [])
#guard covered 1 (ask (.tup [.opt .int, .tup []]) [[s [none_, s []]], [s [some_ w, w]]])

/-! ## Size -/

/-- 40 cases with two `bool` fields each, three branches for each case. -/
def forty (drop : Nat) : List (List Pat) :=
  ((List.range 40).flatMap fun i => [[c i [yes, w]], [c i [w, yes]], [c i [no, no]]]).eraseIdx drop
#guard covered 119 (ask (.wide 40) (forty 120))
#guard missing (c 20 [no, no]) (ask (.wide 40) (forty 62))
#guard missing (c 39 [yes, no]) (ask (.wide 40) (forty 117))

/-- 100 branches on pairs. -/
def pairs (k : Nat) (is : List Nat) : List (List Pat) := is.map fun i => [s [n (i / k), n (i % k)]]
#guard covered 99 (ask (.tup [.num 10, .num 10]) (pairs 10 (List.range 100)))
#guard missing (s [n 4, n 7]) (ask (.tup [.num 10, .num 10]) (pairs 10 ((List.range 100).filter (· ≠ 47))))
#guard covered 100 (ask (.tup [.num 100, .num 100])
  (pairs 100 ((List.range 100).map (· * 101)) ++ [[w], [w]]))
#guard missing (s [n 0, n 1]) (ask (.tup [.num 100, .num 100]) (pairs 100 ((List.range 100).map (· * 101))))
#guard covered 100 (ask (.tup [.num 100, .num 100])
  ((List.range 100).map (fun i => [s [n i, n 0]]) ++ [[s [w, w]]]))

-- An enum with 1000 cases.
#guard covered 999 (ask (.num 1000) ((List.range 1000).map fun i => [n i]))
#guard missing (n 999) (ask (.num 1000) ((List.range 999).map fun i => [n i]))

/-- `Link(Link(... _))`, 200 deep. -/
def deep : Nat → Pat
  | 0 => w
  | k + 1 => c 1 [deep k]
def deepEnd : Nat → Pat
  | 0 => c 0 []
  | k + 1 => c 1 [deepEnd k]
#guard covered 200 (ask .chain ((List.range 200).map (fun k => [deepEnd k]) ++ [[deep 200]]))
#guard missing (deep 200) (ask .chain ((List.range 200).map fun k => [deepEnd k]))

/-- Field `i` of `k` is `p i`, where that says something. -/
def row (k : Nat) (p : Nat → Option Pat) : Pat := s ((List.range k).map fun i => (p i).getD w)
/-- `x i` and `x (i + k)` differ, for one `i < k`; with `all`, or agree in the last. -/
def differ (k : Nat) (all : Bool) : List (List Pat) :=
  ((List.range k).flatMap fun i =>
    [[row (2 * k) fun j => if j = i then yes else if j = i + k then no else none],
     [row (2 * k) fun j => if j = i then no else if j = i + k then yes else none]]) ++
  if all then
    [[row (2 * k) fun j => if j = k - 1 ∨ j = 2 * k - 1 then yes else none],
     [row (2 * k) fun j => if j = k - 1 ∨ j = 2 * k - 1 then no else none]]
  else []
#guard covered 17 (ask (.tup (List.replicate 16 .bool)) (differ 8 true))
#guard missing (s (List.replicate 16 yes)) (ask (.tup (List.replicate 16 .bool)) (differ 8 false))

/-! The limit: 100000 kinds of values are looked into, more are not. -/

/-- Branch `i` asks for case 3 in field `i`. -/
def oneEach (k : Nat) : List (List Pat) :=
  (List.range k).map fun i => [row k fun j => if j = i then some (n 3) else none]
#guard kinds split (.tup (List.replicate 5 (.num 10))) ((oneEach 5).flatten) == 100000
#guard missing (s (List.replicate 5 (n 0))) (ask (.tup (List.replicate 5 (.num 10))) (oneEach 5))
#guard covered 5 (ask (.tup (List.replicate 5 (.num 10))) (oneEach 5 ++ [[s (List.replicate 5 w)], [w]]))
#guard large (ask (.tup (List.replicate 6 (.num 10))) (oneEach 6))
#guard covered 7 (ask (.tup (List.replicate 6 (.num 10))) (oneEach 6 ++ [[s (List.replicate 6 w)], [w], [w]]))
#guard large (ask (.tup (List.replicate 40 .bool)) (differ 20 true))
#guard covered 42 (ask (.tup (List.replicate 40 .bool)) (differ 20 true ++ [[w]]))

#eval CheckTotal.assertCleanClosure [``Types.Match.cover] [`Types]

end SpecAudit.Dec.Cover
