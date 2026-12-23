import Problems.Table.Forms

/-
Programs made at random from what the writer does with values that slots lend: reads of
objects, texts, optional ones and records, steps that borrow or take them and that let others
run or not, values made of them, their parts, and branches that take them apart. Each has to keep the rules of
Core-E (`Check.Fit`). The order in which copies have to be made is hard to see through by
hand, since a copy ends the loans of what was read before it.
-/

namespace Problems.Table.Loans
open Check Types CoreK Sample

abbrev obj : Ty := .cls (.engine Front.Word.RefCounted) []
abbrev str : Ty := .builtin .string
abbrev pair : Ty := .record [1, 2] [obj, str]

/-- What there is so far. -/
abbrev Have := List ((t : Ty) × Val t)

/-- A generator of numbers (Knuth's MMIX constants), of which the high bits are used. -/
structure Dice where
  seed : UInt64

def Dice.roll (d : Dice) (n : Nat) : Nat × Dice :=
  let s := d.seed * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, ⟨s⟩)

abbrev Gen := StateT Dice W

def roll (n : Nat) : Gen Nat := modifyGet (·.roll n)

def step {ps : List Ty} {r : Ty} (row : Names → Row ps r) (vs : Vals ps) : Gen (Val r) := (row names).run names vs .none

/-- `slots[i]` of a list of `t`. -/
def read {t : Ty} (slots : Val (.array t)) : Gen (Val t) := do step (Library.array_at · t) (.cons slots (.cons (.int 0) .nil))

/-- A part of a record. -/
def part {s r : Ty} (name : String) (_ : Names) : Row [s] r where
  op ps _ := do return .field ((← ps).headD 0) name
  lent := [0]
  part := true

structure Slots where
  objs  : Val (.array obj)
  strs  : Val (.array str)
  maybe : Val (.array (.option obj))
  pairs : Val (.array pair)

/-- One of them, and the others. -/
def pick (xs : Have) : Gen (Option (((t : Ty) × Val t) × Have)) := do
  if xs.isEmpty then return none
  let i ← roll xs.length
  return xs[i]?.map (·, xs.eraseIdx i)

/-- `fuel` steps, each on what is there. -/
def steps (s : Slots) : (fuel : Nat) → Have → Gen Have
  | 0, xs => return xs
  | fuel + 1, xs => do
    let next ← go fuel xs (← roll 14)
    steps s fuel next
termination_by fuel => (fuel, 0)
where
  go (fuel : Nat) (xs : Have) : Nat → Gen Have
    | 0 | 1 => return ⟨_, ← read s.objs⟩ :: xs
    | 2 => return ⟨_, ← read s.strs⟩ :: xs
    | 3 => return ⟨_, ← read s.maybe⟩ :: xs
    | 4 => do let _ ← step (Library.array_reverse · str) (.cons s.strs .nil); return xs
    | 5 => return ⟨_, ← read s.pairs⟩ :: xs
    | k => do
      let some (⟨a, x⟩, others) ← pick xs | return xs
      let some (⟨b, y⟩, rest) ← pick others | return xs
      -- What a step takes is not there any more. An expression uses each value once.
      let two (name : Lean.Name) (lent : List Nat) (yields : Bool) : Gen Have := do
        let _ ← step (r := .void) (fun N => request N name [a, b] lent { yields }) (.cons x (.cons y .nil))
        return (if lent.contains 0 then [⟨a, x⟩] else []) ++ (if lent.contains 1 then [⟨b, y⟩] else []) ++ rest
      match k - 1 with
      | 5 => two `test.look [0, 1] false
      | 6 => two `test.lend [0, 1] true
      | 7 => two `test.take [] false
      | 8 => two `test.call [] true
      | 9 => two `test.mixed [0] true
      | 10 => return ⟨_, ← step (makeSome · (t := a)) (.cons x .nil)⟩ :: others
      | _ =>
        -- An optional is taken apart, and its part used among the rest. Of a record, a part goes
        -- on beside it, and so does the other one some time.
        match a, x with
        | .record [_, _] [.cls c [], .builtin .string], x =>
          if (← roll 2) = 0 then return ⟨_, ← step (part (r := .cls c []) "_0") (.cons x .nil)⟩ :: xs
          else return ⟨_, ← step (part (r := str) "_1") (.cons x .nil)⟩ :: xs
        | .option t, x => do
          let d ← get
          let arm (vs : Have) (seed : UInt64) : W (Block .void) :=
            block (do let _ ← (steps s fuel (vs ++ xs)).run ⟨seed⟩; return nothing .void) .none
          let _ ← (x.cases names (t := .void) .option (loc := .none)
            (.cons (fun .nil => arm [] d.seed) (.cons (fun (.cons p .nil) => arm [⟨t, p⟩] (d.seed + 1)) .nil)) : W (Val .void))
          let _ ← roll 2
          return xs
        | _, _ => return xs
  termination_by _ => (fuel, 1)

/-- Why the program of this seed breaks a rule, if it does. -/
def broken (seed length : Nat) : Option String :=
  (written (ps := [.array obj, .array str, .array (.option obj), .array pair]) (t := .void) fun
    | .cons objs (.cons strs (.cons maybe (.cons pairs .nil))) => do
      let _ ← (steps { objs, strs, maybe, pairs } length []).run ⟨.ofNat seed⟩
      return nothing .void).2

#guard (List.range 1500).all fun seed => broken seed (4 + seed % 9) == none

end Problems.Table.Loans
